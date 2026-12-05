module

public import Astral.Defs
public import Astral.Approach.Median
public import Astral.Approach.Nonbinary

/-!
# The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `Astral.Defs`, in the namespace
`AstralChallenge`, which import only Mathlib. The library states the paper's results with the
definitions of `Phylogenetics` and of its own modules, which have the same text. This module proves
that the two agree, so that the Solution can apply the library's theorems to the Challenge's
statements.

The bridge of the multispecies coalescent (`forestDist_eq`, `SpeciesTree.toRoot` and its lemmas)
is adapted from `Allman2011/Bridge.lean` of lean4-allman2011 (commit `d4ada2c`, Apache-2.0).

* `SpeciesTree.toRoot`: the species tree of `Phylogenetics` with the same clusters and lengths;
  `forestDist_eq`, `SpeciesTree.rootedDist_toRoot`: the two multispecies coalescents agree;
  `isMSCSample_iff`: so do samples.
* `astralValue_eq`, `isTraceback_iff`: the two recursions and backtrackings agree; hence
  `isAstralOutput_iff`, `returns_iff`.
* `isMQSSTOptimal_iff`, `astralOperations_eq`: MQSST and the counts of operations.
-/

@[expose] public noncomputable section

namespace AstralChallenge

open Finset MeasureTheory
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-! ### The multispecies coalescent -/

theorem childClusters_eq (H : Finset (Finset X)) (A : Finset X) :
    childClusters H A = Phylogenetics.childClusters H A := rfl

theorem unroot_eq (G : Finset (Finset L)) : unroot G = Phylogenetics.unroot G := rfl

/-- The multispecies coalescent of the Challenge is that of `Phylogenetics`. -/
theorem forestDist_eq (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X) (A : Finset X)
    (G : Finset (Finset L)) : forestDist H len s A G = Phylogenetics.forestDist H len s A G := by
  induction h : #A using Nat.strong_induction_on generalizing A G with
  | _ n ih =>
    rw [forestDist, Phylogenetics.forestDist]
    refine sum_congr rfl fun f _ => ?_
    congr 1
    refine prod_congr rfl fun B _ => ih #B.1 ?_ B.1 (f B) rfl
    exact h ▸ card_lt_card (mem_filter.1 B.2).2.1

namespace SpeciesTree

/-- The species tree of `Phylogenetics` with the same clusters and lengths. -/
def toRoot (σ : SpeciesTree X) : Phylogenetics.SpeciesTree X where
  clusters := σ.clusters
  univ_mem := σ.univ_mem
  singleton_mem := σ.singleton_mem
  nonempty_of_mem := σ.nonempty_of_mem
  laminar := σ.laminar
  length := σ.length
  length_pos := σ.length_pos

@[simp] theorem toRoot_clusters (σ : SpeciesTree X) : σ.toRoot.clusters = σ.clusters := rfl

@[simp] theorem toRoot_length (σ : SpeciesTree X) : σ.toRoot.length = σ.length := rfl

theorem isBinary_toRoot (σ : SpeciesTree X) : σ.toRoot.IsBinary ↔ σ.IsBinary := Iff.rfl

theorem rootedDist_toRoot (σ : SpeciesTree X) (s : L → X) :
    σ.toRoot.rootedDist s = σ.rootedDist s :=
  funext fun G => (forestDist_eq σ.clusters σ.length s univ G).symm

end SpeciesTree

theorem isMSCSample_iff (σ : SpeciesTree X) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℕ → Ω → Finset (Finset X)) : IsMSCSample σ P G ↔ Astral.IsMSCSample σ.toRoot P G := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i g => by rw [h3, σ.rootedDist_toRoot]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i g => by rw [h3, σ.rootedDist_toRoot]⟩

theorem geneTrees_eq {Ω : Type*} (G : ℕ → Ω → Finset (Finset X)) (k : ℕ) (ω : Ω) :
    geneTrees G k ω = Astral.geneTrees G k ω := rfl

/-! ### Trees, quartet trees and MQSST -/

omit [DecidableEq X] in
theorem isHierarchy_iff (H : Finset (Finset X)) : IsHierarchy H ↔ Phylogenetics.IsHierarchy H :=
  Iff.rfl

theorem isBinaryTree_iff (T : Finset (Finset X)) : IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T :=
  Iff.rfl

omit [Fintype X] in
theorem quartetTree_eq : QuartetTree X = Phylogenetics.QuartetTree X := rfl

omit [Fintype X] in
theorem displays_iff (T : Finset (Finset X)) (s : QuartetTree X) :
    Displays T s ↔ Phylogenetics.Displays T s := Iff.rfl

theorem quartetSupport_eq (w : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    quartetSupport w T = Phylogenetics.quartetSupport w T := by
  unfold quartetSupport Phylogenetics.quartetSupport
  congr 1

omit [Fintype X] in
theorem geneWeight_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) :
    geneWeight 𝒯 = Astral.geneWeight 𝒯 := rfl

theorem score_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (T : Finset (Finset X)) :
    score 𝒯 T = Astral.score 𝒯 T := quartetSupport_eq _ _

theorem isBipartition_iff (b : Finset (Finset X)) : IsBipartition b ↔ Astral.IsBipartition b :=
  Iff.rfl

omit [Fintype X] in
theorem sides_eq (𝒳 : Finset (Finset (Finset X))) : sides 𝒳 = Astral.sides 𝒳 := rfl

theorem drawsFrom_iff (T : Finset (Finset X)) (𝒳 : Finset (Finset (Finset X))) :
    DrawsFrom T 𝒳 ↔ Astral.DrawsFrom T 𝒳 := Iff.rfl

theorem defaultBipartitions_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) :
    defaultBipartitions 𝒯 = Astral.defaultBipartitions 𝒯 := rfl

theorem allBipartitions_eq : (allBipartitions : Finset (Finset (Finset X))) = Astral.allBipartitions :=
  rfl

theorem isMQSSTOptimal_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : IsMQSSTOptimal 𝒯 𝒳 T ↔ Astral.IsMQSSTOptimal 𝒯 𝒳 T := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun T' h h' => by rw [← score_eq, ← score_eq]; exact h3 T' h h'⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun T' h h' => by rw [score_eq, score_eq]; exact h3 T' h h'⟩

/-! ### The dynamic program -/

theorem tripartitionWeight_eq (w : QuartetTree X → ℝ) (A B C : Finset X) :
    tripartitionWeight w A B C = Phylogenetics.tripartitionWeight w A B C := by
  unfold tripartitionWeight Phylogenetics.tripartitionWeight
  congr 1

omit [Fintype X] in
theorem astralSplits_eq (𝒞 : Finset (Finset X)) (C : Finset X) :
    astralSplits 𝒞 C = Phylogenetics.astralSplits 𝒞 C := rfl

/-- The recursion of the Challenge is that of `Phylogenetics`. -/
theorem astralValue_eq (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    astralValue w 𝒞 C = Phylogenetics.astralValue w 𝒞 C := by
  induction h : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h1 : C.card = 1
    · rw [astralValue, ite_eq_left h1, Phylogenetics.astralValue_of_card_eq_one w 𝒞 h1]
    · rw [astralValue, ite_eq_right h1, Phylogenetics.astralValue_of_card_ne_one w 𝒞 h1,
        ← Finset.sup_attach (Phylogenetics.astralSplits 𝒞 C) (fun A =>
          Phylogenetics.astralValue w 𝒞 A + Phylogenetics.astralValue w 𝒞 (C \ A) +
            ((Phylogenetics.tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ))]
      refine Finset.sup_congr rfl fun A _ => ?_
      have hA' := (mem_filter.1 A.2)
      rw [ih #A.1 (h ▸ card_lt_card hA'.2.2.1) A.1 rfl,
        ih #(C \ A.1) (h ▸ card_lt_card (sdiff_ssubset hA'.2.2.1.subset hA'.2.1)) _ rfl,
        tripartitionWeight_eq]

theorem optimalSplits_eq (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    optimalSplits w 𝒞 C = Phylogenetics.optimalSplits w 𝒞 C := by
  unfold optimalSplits Phylogenetics.optimalSplits
  refine filter_congr fun A _ => ?_
  rw [astralValue_eq, astralValue_eq, astralValue_eq, tripartitionWeight_eq]

/-- Backtracking in the Challenge is backtracking in `Phylogenetics`. -/
theorem isTraceback_iff (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X)
    (R : Finset (Finset X)) : IsTraceback w 𝒞 C R ↔ Phylogenetics.IsTraceback w 𝒞 C R := by
  constructor
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA _ _ ih₁ ih₂ => exact .node (optimalSplits_eq w 𝒞 _ ▸ hA) ih₁ ih₂
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA _ _ ih₁ ih₂ => exact .node ((optimalSplits_eq w 𝒞 _).symm ▸ hA) ih₁ ih₂

theorem isAstralOutput_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X))
    (𝒳 : Finset (Finset (Finset X))) (T : Finset (Finset X)) :
    IsAstralOutput 𝒯 𝒳 T ↔ Astral.IsAstralOutput 𝒯 𝒳 T := by
  unfold IsAstralOutput Astral.IsAstralOutput
  exact exists_congr fun R => and_congr_left fun _ => isTraceback_iff _ _ _ _

theorem returns_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Returns 𝒯 𝒳 T ↔ Astral.Returns 𝒯 𝒳 T := by
  unfold Returns Astral.Returns
  simp only [isAstralOutput_iff]

/-! ### The counts of operations -/

theorem isVertexPartition_iff (T P : Finset (Finset X)) :
    IsVertexPartition T P ↔ Phylogenetics.IsVertexPartition T P := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩

theorem vertices_eq (T : Finset (Finset X)) : vertices T = Astral.vertices T := by
  unfold vertices Astral.vertices
  exact filter_congr fun P _ => isVertexPartition_iff T P

theorem astralOperations_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒞 : Finset (Finset X)) :
    astralOperations 𝒯 𝒞 = Astral.astralOperations 𝒯 𝒞 := by
  unfold astralOperations Astral.astralOperations weightOperations Astral.weightOperations
  simp only [vertices_eq]
  rfl

end AstralChallenge
