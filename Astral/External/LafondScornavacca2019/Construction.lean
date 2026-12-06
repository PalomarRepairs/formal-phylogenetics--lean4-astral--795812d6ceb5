module

public import Astral.External.LafondScornavacca2019.Caterpillar
public import Complexity.CyclicOrdering.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The instance of Lafond and Scornavacca's reduction

M. Lafond, C. Scornavacca, *On the Weighted Quartet Consensus problem*, Theor. Comput. Sci. 769
(2019) 1–17, Section 3. From an instance of Cyclic Ordering with the triples `C`, each triple
`(a, b, c)` gives six augmented caterpillars, two for each of its pairs `a < b`, `b < c`, `c < a`:
for the pair `u < v`, the caterpillar `(W|u|v|s₁|…|Z)`, with the other elements in increasing
order, and `(W|…|s₁|u|v|Z)`, with them in decreasing order (`geneTree`). The source orders the
other elements arbitrarily; here by their index.

The quartet trees of a tree on these leaves are of three kinds, by the leaves of `W` and of `Z`
they hold: two of `W` or two of `Z` (`IsB`, the source's `B(T)`), one of each (`IsWZ`, the source's
in- and out-quartets), and at most one of either (`IsR`).
-/

@[expose] public noncomputable section

namespace External.LafondScornavacca2019

open Finset Phylogenetics
open scoped Classical

variable {n N : ℕ}

/-! ### Lemma 1 -/

/-- **Lemma 1** (`lafond2019:lem:triples-to-pairs`, Lafond, Scornavacca 2019, Lemma 1). A linear
ordering satisfies the triple `(a, b, c)` of distinct elements if and only if exactly two of `a < b`, `b < c`,
`c < a` hold in it. -/
theorem isCyclic_iff {π : Fin n ≃ Fin n} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) :
    CyclicOrdering.IsCyclic π (a, b, c) ↔
      (if π a < π b then 1 else 0) + (if π b < π c then 1 else 0) +
        (if π c < π a then 1 else 0) = 2 := by
  have h1 : π a ≠ π b := fun h => hab (π.injective h)
  have h2 : π b ≠ π c := fun h => hbc (π.injective h)
  have h3 : π c ≠ π a := fun h => hca (π.injective h)
  unfold CyclicOrdering.IsCyclic
  simp only [Fin.lt_def] at *
  have h1' : (π a : ℕ) ≠ π b := fun h => h1 (Fin.ext h)
  have h2' : (π b : ℕ) ≠ π c := fun h => h2 (Fin.ext h)
  have h3' : (π c : ℕ) ≠ π a := fun h => h3 (Fin.ext h)
  split_ifs <;> omega

/-! ### The gene trees -/

/-- The pair of the triple `t = (a, b, c)` with index `r`: `(a, b)`, `(b, c)` and `(c, a)`. -/
def pairOf (t : Fin n × Fin n × Fin n) (r : Fin 3) : Fin n × Fin n :=
  ![(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] r

/-- The positions in the caterpillar `(W|u|v|s₁|…|Z)`: `u`, then `v`, then the other elements in
increasing order. -/
def fwd (u v : Fin n) (x : Fin n) : ℕ := if x = u then 0 else if x = v then 1 else 2 + x

/-- The positions in the caterpillar `(W|…|s₁|u|v|Z)`: the other elements in decreasing order, then
`u`, then `v`. -/
def bwd (u v : Fin n) (x : Fin n) : ℕ :=
  if x = u then 3 * n else if x = v then 3 * n + 1 else 2 * n - x

theorem fwd_injective (u v : Fin n) : Function.Injective (fwd u v) := by
  intro x y h
  unfold fwd at h
  split_ifs at h <;> subst_vars <;> first | rfl | omega

theorem bwd_injective (u v : Fin n) : Function.Injective (bwd u v) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  unfold bwd at h
  split_ifs at h <;> subst_vars <;> first | rfl | omega

/-- The positions of the elements in the gene tree with index `g = (k, r, d)`: for the pair `r` of
the triple `C k`, the caterpillar with the other elements increasing (`d = true`) or decreasing. -/
def genePos {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) (g : Fin m × Fin 3 × Bool) : Fin n → ℕ :=
  if g.2.2 then fwd (pairOf (C g.1) g.2.1).1 (pairOf (C g.1) g.2.1).2
  else bwd (pairOf (C g.1) g.2.1).1 (pairOf (C g.1) g.2.1).2

/-- The gene tree with index `g`. -/
def geneTree {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) (g : Fin m × Fin 3 × Bool) :
    Finset (Finset (Leaf n N)) :=
  tree (genePos C g)

/-- The indices of the gene trees, numbered: `(k, r, d)` is `6k + 2r + d`. -/
def geneIndex (m : ℕ) : Fin m × Fin 3 × Bool ≃ Fin (m * 6) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv)).trans finProdFinEquiv

/-- The gene trees of the instance, as a list. -/
def geneTrees {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) :
    Fin (m * 6) → Finset (Finset (Leaf n N)) :=
  fun i => geneTree C ((geneIndex m).symm i)

/-- The triples have distinct elements. -/
def Distinct {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) : Prop :=
  ∀ k, (C k).1 ≠ (C k).2.1 ∧ (C k).2.1 ≠ (C k).2.2 ∧ (C k).2.2 ≠ (C k).1

theorem pairOf_ne {t : Fin n × Fin n × Fin n} (ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
    (r : Fin 3) : (pairOf t r).1 ≠ (pairOf t r).2 := by
  fin_cases r
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

theorem genePos_injective {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) (g : Fin m × Fin 3 × Bool) : Function.Injective (genePos C g) := by
  unfold genePos
  split_ifs
  · exact fwd_injective _ _
  · exact bwd_injective _ _

/-- The gene trees are binary trees on all the leaves. -/
theorem isBinaryTree_geneTree (hN : 0 < N) {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n)
    (g : Fin m × Fin 3 × Bool) : IsBinaryTree (geneTree (N := N) C g) :=
  isBinaryTree_tree hN (genePos_injective C g)

/-- The score of a tree `M` against the gene trees: the number of their quartet trees, with
multiplicity, that `M` displays. -/
def score' {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) (M : Finset (Finset (Leaf n N))) : ℕ :=
  ∑ g, #(univ.filter fun s => Displays M s ∧ Displays (geneTree (N := N) C g) s)

/-! ### The three kinds of quartet trees -/

/-- The quartet tree has two leaves of `W` or two leaves of `Z`. -/
abbrev IsB (s : QuartetTree (Leaf n N)) : Prop := 2 ≤ #(s.taxa ∩ wSet) ∨ 2 ≤ #(s.taxa ∩ zSet)

/-- The quartet tree has one leaf of `W` and one of `Z`. -/
abbrev IsWZ (s : QuartetTree (Leaf n N)) : Prop := #(s.taxa ∩ wSet) = 1 ∧ #(s.taxa ∩ zSet) = 1

/-- The quartet tree has at most one leaf of `W` and `Z` together. -/
abbrev IsR (s : QuartetTree (Leaf n N)) : Prop := #(s.taxa ∩ wSet) + #(s.taxa ∩ zSet) ≤ 1

/-- Every quartet tree is of one of the three kinds, and of one only. -/
theorem card_filter_eq_add (P : QuartetTree (Leaf n N) → Prop) [DecidablePred P] :
    #(univ.filter P) = #(univ.filter fun s => P s ∧ IsB s) + #(univ.filter fun s => P s ∧ IsWZ s) +
      #(univ.filter fun s => P s ∧ IsR s) := by
  rw [card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hP : P s
  · simp only [hP, true_and, ite_true, IsB, IsWZ, IsR]
    split_ifs <;> omega
  · simp [hP]

end External.LafondScornavacca2019
