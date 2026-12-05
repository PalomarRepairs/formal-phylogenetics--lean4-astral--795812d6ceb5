module

public import Allman2011.FourTaxa.Analysis

/-!
# No anomalous unrooted gene trees on four taxa (Degnan 2013)

J. H. Degnan, *Anomalous unrooted gene trees*, Syst. Biol. 62 (2013) 574–590, Introduction: on four
taxa, "taking the most frequently occurring unrooted gene-tree topology is a consistent estimator of
the unrooted species-tree topology". Mirarab et al. 2014 use it in the proof of their Theorem 2,
"Unrooted quartet trees do not have anomaly zones (Degnan, 2013)", in the strict form: the quartet
topology of the species tree "will have higher probability than either of the two alternative
topologies".

Degnan argues from the most probable rooted gene tree, whose unrooted topology always matches the
species tree on four taxa. The proof here takes the probabilities of the unrooted gene trees on
four taxa from Allman, Degnan, Rhodes (2011), Section 4.1, as formalized in lean4-allman2011:
`1 - (2/3) e^{-t}` for the matching tree and `(1/3) e^{-t}` for each other quartet tree, where
`t > 0` is the length of the internal edge (`Allman2011.four_unrootedDist_of_mem`,
`Allman2011.four_unrootedDist_of_ne_of_isBinary`), and `0` for every other topology
(`Allman2011.four_unrootedDist_eq_zero`).
-/

@[expose] public section

namespace External.Degnan2013

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **No anomalous unrooted gene tree on four taxa** (`degnan2013:four`, Degnan 2013, Introduction).
For a binary species tree on four taxa, the unrooted gene tree topology that matches the species
tree is strictly more probable than every other unrooted topology. -/
theorem unrootedDist_lt_matching (hX : Fintype.card X = 4) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    {T : Finset (Finset X)} (hT : T ≠ unroot σ.clusters) :
    σ.unrootedDist id T < σ.unrootedDist id (unroot σ.clusters) := by
  sorry

end External.Degnan2013
