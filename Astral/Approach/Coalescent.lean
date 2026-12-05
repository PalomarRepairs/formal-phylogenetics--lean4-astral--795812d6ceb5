module

public import Astral.Approach.MQSST
public import Astral.External.Degnan2013.FourTaxa
public import Phylogenetics.MSC.Defs
public import Mathlib.Probability.Independence.Basic

/-!
# Gene trees under the multispecies coalescent

The model of Mirarab et al. 2014, Theorem 2: gene trees evolve independently within the species
tree under the multispecies coalescent, with one lineage per species; ASTRAL takes their unrooted
topologies as input. The proof of Theorem 2 begins: "Unrooted quartet trees do not have anomaly
zones (Degnan, 2013); therefore ... each quartet topology induced by the species tree will have
higher probability than either of the two alternative topologies."

## Conventions

* A species tree is `Phylogenetics.SpeciesTree`: a rooted tree with positive lengths, in coalescent
  units, on its edges below the root. A rooted gene tree is the set of its clusters; its law is
  `Phylogenetics.SpeciesTree.rootedDist σ id`.
* `IsMSCSample σ P G`: the random rooted gene trees `G 0, G 1, …` on the probability space `(Ω, P)`
  are independent, each with the law of the multispecies coalescent on `σ`. ASTRAL's input after
  `k` genes is `geneTrees G k ω`, the unrooted topologies of the first `k`.
* The probability that a gene tree induces the quartet tree `s` is
  `Phylogenetics.displayCF (σ.rootedDist id) unroot s`.
-/

@[expose] public noncomputable section

universe u

namespace Astral

open Finset Phylogenetics MeasureTheory
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A sequence of independent rooted gene trees, each with the law of the multispecies coalescent on
the species tree `σ`, with one lineage per species. -/
structure IsMSCSample (σ : SpeciesTree X) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℕ → Ω → Finset (Finset X)) : Prop where
  /-- The gene trees are random variables. -/
  measurable : ∀ i g, MeasurableSet (G i ⁻¹' {g})
  /-- The gene trees are independent. -/
  indep : ∀ (s : Finset ℕ) (g : ℕ → Finset (Finset X)),
    P (⋂ i ∈ s, G i ⁻¹' {g i}) = ∏ i ∈ s, P (G i ⁻¹' {g i})
  /-- Each gene tree has the law of the multispecies coalescent on `σ`. -/
  law : ∀ i g, P.real (G i ⁻¹' {g}) = σ.rootedDist id g

/-- Samples exist: for every species tree, some probability space carries a sequence of independent
gene trees from the multispecies coalescent on it (the product of copies of its law), so that the
statements about samples are not vacuous. -/
theorem exists_isMSCSample {X : Type u} [Fintype X] [DecidableEq X] (σ : SpeciesTree X) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : ℕ → Ω → Finset (Finset X)), IsMSCSample σ P G := by
  sorry

/-- ASTRAL's input after `k` genes: the unrooted topologies of the first `k` gene trees. -/
def geneTrees {Ω : Type*} (G : ℕ → Ω → Finset (Finset X)) (k : ℕ) (ω : Ω) :
    Fin k → Finset (Finset X) :=
  fun i => unroot (G i ω)

/-- **The quartet trees of the species tree are the most probable** (`thm2:quartet`, Mirarab et al.
2014, proof of Theorem 2). For a binary species tree `σ`, each quartet tree induced by `σ` has
higher probability, as a quartet tree of a gene tree, than either of its two alternatives. -/
theorem quartet_prob_lt {σ : SpeciesTree X} (hσ : σ.IsBinary) {s r : QuartetTree X}
    (hs : Displays (unroot σ.clusters) s) (hr : r ∈ s.alternatives) :
    displayCF (σ.rootedDist id) unroot r < displayCF (σ.rootedDist id) unroot s := by
  sorry

end Astral
