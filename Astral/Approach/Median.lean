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

/-- A binary tree violates a quartet tree exactly when it does not display it. -/
theorem violates_iff {T : Finset (Finset X)} (hT : IsBinaryTree T) (s : QuartetTree X) :
    Violates T s ↔ ¬ Displays T s := by
  constructor
  · rintro ⟨r, hr, hd⟩ hs
    exact (QuartetTree.mem_alternatives.1 hr).2
      (hT.isUnrootedTree.displays_unique hd hs (QuartetTree.mem_alternatives.1 hr).1)
  · intro hs
    obtain ⟨r, hr, hd⟩ := hT.exists_displays s.card_taxa
    exact ⟨r, QuartetTree.mem_alternatives.2 ⟨mem_treesOn.1 hr, fun e => hs (e ▸ hd)⟩, hd⟩

/-- **MQSST is a median tree problem** (`median`, Mirarab et al. 2014, Section 2). For a binary tree
`T`, the total distance to the gene trees is the number of their quartet trees minus the score of
`T`; so among binary trees, maximizing the score and minimizing the distance are the same. -/
theorem median_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {T T' : Finset (Finset X)}
    (hT : IsBinaryTree T) (hT' : IsBinaryTree T') :
    medianDistance 𝒯 T = ∑ i, (#(univ.filter fun s => Displays (𝒯 i) s) : ℝ) - score 𝒯 T ∧
      (score 𝒯 T' ≤ score 𝒯 T ↔ medianDistance 𝒯 T ≤ medianDistance 𝒯 T') := by
  -- the distance and the score through the quartet trees shared with each gene tree
  have key : ∀ {U : Finset (Finset X)}, IsBinaryTree U →
      medianDistance 𝒯 U = ∑ i, (#(univ.filter fun s => Displays (𝒯 i) s) : ℝ) - score 𝒯 U := by
    intro U hU
    have h1 : ∀ i, (#(univ.filter fun s => Displays (𝒯 i) s ∧ Violates U s) : ℝ) =
        #(univ.filter fun s => Displays (𝒯 i) s) -
          #(univ.filter fun s => Displays (𝒯 i) s ∧ Displays U s) := by
      intro i
      have hsplit := card_filter_add_card_filter_not
        (s := univ.filter fun s => Displays (𝒯 i) s) (fun s => Displays U s)
      rw [filter_filter, filter_filter] at hsplit
      have e : univ.filter (fun s => Displays (𝒯 i) s ∧ Violates U s) =
          univ.filter (fun s => Displays (𝒯 i) s ∧ ¬ Displays U s) :=
        filter_congr fun s _ => by rw [violates_iff hU]
      rw [e]
      have : (#(univ.filter fun s => Displays (𝒯 i) s ∧ Displays U s) : ℝ) +
          #(univ.filter fun s => Displays (𝒯 i) s ∧ ¬ Displays U s) =
            #(univ.filter fun s => Displays (𝒯 i) s) := by exact_mod_cast hsplit
      linarith
    have h2 : score 𝒯 U = ∑ i, (#(univ.filter fun s => Displays (𝒯 i) s ∧ Displays U s) : ℝ) := by
      unfold score quartetSupport geneWeight quartetCount
      have : ∀ s : QuartetTree X, (if Displays U s then
          (#(univ.filter fun i => Displays (id (𝒯 i)) s) : ℝ) else 0) =
          ∑ i, if Displays (𝒯 i) s ∧ Displays U s then (1 : ℝ) else 0 := by
        intro s
        split_ifs with h
        · rw [sum_boole]
          simp [h]
        · simp [h]
      simp_rw [this]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_boole _ _
    unfold medianDistance
    rw [h2, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => h1 i
  refine ⟨key hT, ?_⟩
  rw [key hT, key hT']
  constructor <;> intro h <;> linarith

/-- **The median tree is consistent** (`median:consistent`, Mirarab et al. 2014, Section 2: "Theorem 2
asserts that the median tree (under this definition) is a statistically consistent estimator"). With
high probability, the unrooted species tree is the only binary tree of minimum total distance to the
gene trees: a median tree maximizes the score (`median_iff`), so ASTRAL run exactly can return it,
and by Theorem 2 ASTRAL returns only the species tree. -/
theorem median_consistent {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | ∀ T, IsBinaryTree T →
      (∀ T', IsBinaryTree T' → medianDistance (geneTrees G k ω) T ≤ medianDistance (geneTrees G k ω) T') →
        T = unroot σ.clusters}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (theorem2_exact hσ hG) tendsto_const_nhds
    (fun k => measure_mono fun ω hω => ?_) fun k => prob_le_one
  intro T hT hmin
  exact hω.2 T (isAstralOutput_of_isMQSSTOptimal _ isBipartition_of_mem_allBipartitions
    ⟨hT, drawsFrom_allBipartitions hT.isUnrootedTree,
      fun T' hT' _ => (median_iff (geneTrees G k ω) hT hT').2.2 (hmin T' hT')⟩)

end Astral
