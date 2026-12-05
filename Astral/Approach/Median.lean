module

public import Astral.Approach.Theorem2

/-!
# MQSST as a median tree problem

Mirarab et al. 2014, Section 2, after Theorem 2: "the MQSST optimization problem could be expressed
as finding a median tree, where instead of finding a species tree that maximizes the total number
of quartet trees that it satisfies, we would seek a species tree that has a minimum total distance
to the input gene trees, where the distance is the number of quartet trees that it violates. Then,
Theorem 2 asserts that the median tree (under this definition) is a statistically consistent
estimator of the species tree, under the multi-species coalescent model."

## Conventions

* A tree violates a quartet tree when it induces another quartet tree on the same four species
  (`Violates`); the distance from `T` to a gene tree `g` is the number of quartet trees of `g` that
  `T` violates, and `medianDistance 𝒯 T` sums it over the gene trees.
* Median trees are over binary trees, as MQSST is.
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The tree `T` violates the quartet tree `s`: it induces one of the alternatives of `s`. -/
def Violates (T : Finset (Finset X)) (s : QuartetTree X) : Prop :=
  ∃ r ∈ s.alternatives, Displays T r

/-- The total distance from `T` to the gene trees `𝒯`: the number of quartet trees of each gene tree
that `T` violates, summed over the gene trees. -/
def medianDistance {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (T : Finset (Finset X)) : ℝ :=
  ∑ i, (#(univ.filter fun s => Displays (𝒯 i) s ∧ Violates T s) : ℝ)

/-- **MQSST is a median tree problem** (`median`, Mirarab et al. 2014, Section 2). For a binary tree
`T`, the total distance to the gene trees is the number of their quartet trees minus the score of
`T`; so among binary trees, maximizing the score and minimizing the distance are the same. -/
theorem median_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {T T' : Finset (Finset X)}
    (hT : IsBinaryTree T) (hT' : IsBinaryTree T') :
    medianDistance 𝒯 T = ∑ i, (#(univ.filter fun s => Displays (𝒯 i) s) : ℝ) - score 𝒯 T ∧
      (score 𝒯 T' ≤ score 𝒯 T ↔ medianDistance 𝒯 T ≤ medianDistance 𝒯 T') := by
  sorry

/-- **The median tree is consistent** (`median:consistent`, Mirarab et al. 2014, Section 2). With
high probability, the unrooted species tree is the only binary tree of minimum total distance to
the gene trees. -/
theorem median_consistent {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | ∀ T, IsBinaryTree T →
      (∀ T', IsBinaryTree T' → medianDistance (geneTrees G k ω) T ≤ medianDistance (geneTrees G k ω) T') →
        T = unroot σ.clusters}) atTop (𝓝 1) := by
  sorry

end Astral
