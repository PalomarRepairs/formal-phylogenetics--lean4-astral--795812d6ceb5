module

public import Astral.Defs
public import Astral.Bridge
public import Allman2011.Introduction.Equation1

/-! # ASTRAL (Mirarab et al. 2014): the proofs of the statements of record

Restates each theorem of `Astral.Challenge` word for word, in the namespace
`AstralChallenge`, and proves it from the library, through the agreement of the Challenge's
definitions with those of the library (`Astral.Bridge`). It is the entry point of the library.
The compared theorem on three taxa is Equation (1) of Allman, Degnan, Rhodes 2011, from
lean4-allman2011.
-/

@[expose] public noncomputable section

universe u

namespace AstralChallenge

open Finset MeasureTheory Filter Topology Real
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 1, its optimality** (Mirarab et al. 2014, Section 2). -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) (hfeas : ∃ T, IsBinaryTree T ∧ DrawsFrom T 𝒳) :
    (∃ T, IsAstralOutput 𝒯 𝒳 T) ∧ ∀ T, IsAstralOutput 𝒯 𝒳 T → IsMQSSTOptimal 𝒯 𝒳 T := by
  have h := Astral.theorem1 𝒯 (𝒳 := 𝒳) h𝒳 hfeas
  refine ⟨?_, fun T hT => (isMQSSTOptimal_iff 𝒯 𝒳 T).2 (h.2 T ((isAstralOutput_iff 𝒯 𝒳 T).1 hT))⟩
  obtain ⟨T, hT⟩ := h.1
  exact ⟨T, (isAstralOutput_iff 𝒯 𝒳 T).2 hT⟩

/-- **Theorem 1, its running time** (Mirarab et al. 2014, Section 2; Supplement, Theorem 1). -/
theorem theorem1_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * #𝒳 ^ 2 * k := by
  rw [astralOperations_eq, sides_eq]
  exact Astral.theorem1_time 𝒯 h𝒯 hk h𝒳

/-- **Theorem 1, the default mode** (Mirarab et al. 2014, Section 2; Supplement, Corollary 1). -/
theorem theorem1_default {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) :
    #(defaultBipartitions 𝒯) ≤ 2 * Fintype.card X * k ∧
      astralOperations 𝒯 (sides (defaultBipartitions 𝒯)) ≤ 72 * Fintype.card X ^ 4 * k ^ 3 := by
  rw [defaultBipartitions_eq, astralOperations_eq, sides_eq]
  exact Astral.theorem1_default 𝒯 h𝒯 hk

/-- **Theorem 2, the exact version** (Mirarab et al. 2014, Section 2). -/
theorem theorem2_exact {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) allBipartitions (unroot σ.clusters)})
      atTop (𝓝 1) := by
  have h := Astral.theorem2_exact (σ := σ.toRoot) ((SpeciesTree.isBinary_toRoot σ).2 hσ)
    ((isMSCSample_iff σ P G).1 hG)
  refine Filter.Tendsto.congr (fun k => ?_) h
  congr 1
  ext ω
  exact (returns_iff _ _ _).symm

/-- **Theorem 2, the default mode** (Mirarab et al. 2014, Section 2). -/
theorem theorem2_default {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (defaultBipartitions (geneTrees G k ω))
      (unroot σ.clusters)}) atTop (𝓝 1) := by
  have h := Astral.theorem2_default (σ := σ.toRoot) ((SpeciesTree.isBinary_toRoot σ).2 hσ)
    ((isMSCSample_iff σ P G).1 hG)
  refine Filter.Tendsto.congr (fun k => ?_) h
  congr 1
  ext ω
  exact (returns_iff _ _ _).symm

/-- A compared theorem: for every species tree, some probability space carries a sample of
independent gene trees from the multispecies coalescent on it, so that Theorem 2 is not vacuous. -/
theorem exists_isMSCSample {X : Type u} [Fintype X] [DecidableEq X] (σ : SpeciesTree X) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : ℕ → Ω → Finset (Finset X)), IsMSCSample σ P G := by
  obtain ⟨Ω, mΩ, P, hP, G, hG⟩ := Astral.exists_isMSCSample σ.toRoot
  exact ⟨Ω, mΩ, P, hP, G, (isMSCSample_iff σ P G).2 hG⟩

/-- A compared theorem: for the species tree `((a,b):t,c)` on `a, b, c = 0, 1, 2`, the rooted gene
tree `((a,b),c)` has probability `1 - (2/3) e^{-t}`. -/
theorem rootedDist_three (σ : SpeciesTree (Fin 3))
    (hσ : σ.clusters = {univ, {0}, {1}, {2}, {0, 1}}) :
    σ.rootedDist id {univ, {0}, {1}, {2}, {0, 1}} = 1 - 2 / 3 * exp (-σ.length {0, 1}) := by
  have hc : σ.toRoot.clusters = Phylogenetics.clusters3 := by
    rw [SpeciesTree.toRoot_clusters, hσ]
    decide
  have h := (Allman2011.equation1 σ.toRoot hc).1
  have ht : Phylogenetics.rootedTree3 {0, 1} =
      ({univ, {0}, {1}, {2}, {0, 1}} : Finset (Finset (Fin 3))) := by
    decide
  rw [ht, SpeciesTree.rootedDist_toRoot, SpeciesTree.toRoot_length] at h
  exact h

/-- A compared theorem: if all the gene trees, at least one, are the same binary tree `T`, ASTRAL in
default mode returns `T`. -/
theorem returns_of_forall_eq {k : ℕ} (hk : 1 ≤ k) (𝒯 : Fin k → Finset (Finset X))
    {T : Finset (Finset X)} (hT : IsBinaryTree T) (h𝒯 : ∀ i, 𝒯 i = T) :
    Returns 𝒯 (defaultBipartitions 𝒯) T := by
  rw [returns_iff, defaultBipartitions_eq]
  exact Astral.returns_of_forall_eq hk 𝒯 hT h𝒯

end AstralChallenge
