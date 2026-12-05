module

public import Astral.Approach.Weights

/-!
# The meaning of the recursion

Mirarab et al. 2014, Section 2, and its supplement, Section 1 ("Support of quartet tree `q` for tree
`T_A`", "Computing `C(A)`", "Dynamic Programming Algorithm"). The recursion is
`C(A) = max_{A' ⊂ A; A', A - A' ∈ X*} (C(A') + C(A - A') + W(A'|A - A'|S - A))`, with
`C({x}) = 0` and `W = 0` when `A = S` (`Phylogenetics.astralValue`). `C(A)` is the total support of
the best rooted tree `T_A` on `A`, where a quartet tree `q` of the gene trees contributes `0` if it
conflicts with `T_A` or meets `A` in at most one leaf, and otherwise `1` or `2`, the number of nodes
of `T_A` it maps to (`m(q, T_A)`). Each quartet tree of a binary tree maps to two of its nodes, so
`C(S)` is twice the best MQSST score.

## Conventions

* A rooted binary tree `T_A` on `A` with clusters in `X*` is `Phylogenetics.IsBinaryClusterTree`; its
  nodes are its clusters, and the tripartition of the node `U` is formed by its two children and
  the complement `S - U`, the rest of the species (`Phylogenetics.IsAnchorOf`).
* The supplement defines `C(A)` as a maximum over all rooted binary trees on `A`; the recursion
  computes the maximum over those with clusters in `X*` (`astralValue_eq_sup_nodeCount`). With all
  clusters allowed the two agree (`astralValue_eq_sup_nodeCount` with `𝒞 = univ`).
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `m(q, T_A)`: the number of nodes of the rooted tree `R` to which the quartet tree `s` maps. -/
def nodeCount (R : Finset (Finset X)) (s : QuartetTree X) : ℕ :=
  #(R.filter fun U => IsAnchorOf R U s)

/-- The quartet tree `s` conflicts with the rooted tree `R`: no tree that contains `R` as a subtree
induces it. -/
def ConflictsWith (R : Finset (Finset X)) (s : QuartetTree X) : Prop :=
  ¬ ∃ H, IsHierarchy H ∧ R ⊆ H ∧ Displays (unroot H) s

/-- **The contribution of a quartet tree** (`C-meaning`, Mirarab et al. 2014, Section 2; Supplement,
Section 1, `m(q, T_A)`). For a rooted binary tree `T_A` on `A`, a quartet tree maps to at most two
nodes of `T_A`; to none if it conflicts with `T_A` or meets `A` in at most one leaf; and otherwise
to one or two. -/
theorem nodeCount_spec {𝒞 : Finset (Finset X)} {A : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 A R) (s : QuartetTree X) :
    nodeCount R s ≤ 2 ∧
      ((#(s.taxa ∩ A) ≤ 1 ∨ ConflictsWith R s) → nodeCount R s = 0) ∧
      (¬ (#(s.taxa ∩ A) ≤ 1 ∨ ConflictsWith R s) → nodeCount R s = 1 ∨ nodeCount R s = 2) := by
  sorry

/-- The total support of a rooted tree, `∑_q c(q, T_A) = ∑_q m(q, T_A) · weight(q)`, is the sum of
the weights of the tripartitions of its nodes. -/
theorem treeWeight_eq_sum_nodeCount (w : QuartetTree X → ℝ) (R : Finset (Finset X)) :
    treeWeight w R = ∑ s, (nodeCount R s : ℝ) * w s := by
  sorry

/-- **What the recursion computes** (`C-meaning`, `supp:C-def`). If `A` has a rooted binary tree with
clusters in `X*`, then `C(A)` is the largest total support `∑_q m(q, T_A) · weight(q)` of such a
tree. -/
theorem astralValue_eq_sup_nodeCount (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X))
    {A : Finset X} (h : ∃ R, IsBinaryClusterTree 𝒞 A R) :
    (∃ R, IsBinaryClusterTree 𝒞 A R ∧
        astralValue w 𝒞 A = ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ)) ∧
      ∀ R, IsBinaryClusterTree 𝒞 A R →
        ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 A := by
  sorry

/-- **The total support at a split** (`supp:total-support`, Mirarab et al. 2014, Supplement,
Section 1). The total support of a rooted tree on `A` whose root has the children `A'` and
`A - A'` is the total support of its two subtrees plus the weight `W(A'|A - A'|S - A)` of the
quartet trees that map to its root. -/
theorem total_support (w : QuartetTree X → ℝ) {𝒞 : Finset (Finset X)} {A A' : Finset X}
    {R₁ R₂ : Finset (Finset X)} (hA' : A' ∈ astralSplits 𝒞 A) (h₁ : IsBinaryClusterTree 𝒞 A' R₁)
    (h₂ : IsBinaryClusterTree 𝒞 (A \ A') R₂) :
    ∑ s, (nodeCount (insert A (R₁ ∪ R₂)) s : ℝ) * w s =
      ∑ s, (nodeCount R₁ s : ℝ) * w s + ∑ s, (nodeCount R₂ s : ℝ) * w s +
        tripartitionWeight w A' (A \ A') Aᶜ := by
  sorry

/-- **The root** (`supp:root`, Mirarab et al. 2014, Section 2; Supplement, Section 1). There is no
tripartition at the root: `W(A|S - A|∅) = 0`, so that `C(S) = max_{S' ⊂ S} [C(S') + C(S - S')]`. -/
theorem astralValue_univ (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X))
    (hX : Fintype.card X ≠ 1) :
    (∀ A : Finset X, tripartitionWeight w A (univ \ A) (univ : Finset X)ᶜ = 0) ∧
      astralValue w 𝒞 univ =
        (astralSplits 𝒞 univ).attach.sup fun A =>
          astralValue w 𝒞 A.1 + astralValue w 𝒞 (univ \ A.1) := by
  sorry

/-- **The final score** (`final-score`, Mirarab et al. 2014, Section 2; Supplement, Section 1). Each
quartet tree induced by a binary tree maps to exactly two of its nodes, so the dynamic program
counts each quartet tree twice: the tree that backtracking produces has score `C(S)/2`. -/
theorem final_score {w : QuartetTree X → ℝ} {𝒞 : Finset (Finset X)} {R : Finset (Finset X)}
    (h : IsTraceback w 𝒞 univ R) :
    astralValue w 𝒞 univ = ((2 * quartetSupport w (unroot R) : ℝ) : WithBot ℝ) := by
  sorry

/-- **The best MQSST score is half of `C(S)`** (`supp:half`, Mirarab et al. 2014, Supplement,
Section 1). -/
theorem mqsst_score_eq_half {k : ℕ} {𝒯 : Fin k → Finset (Finset X)}
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) {T : Finset (Finset X)}
    (hT : IsMQSSTOptimal 𝒯 𝒳 T) :
    astralValue (geneWeight 𝒯) (sides 𝒳) univ = ((2 * score 𝒯 T : ℝ) : WithBot ℝ) := by
  sorry

end Astral
