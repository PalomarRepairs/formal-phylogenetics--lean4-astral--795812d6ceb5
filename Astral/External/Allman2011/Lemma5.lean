module

public import Allman2011.Identifiability.Lemma5

/-!
# Allman, Degnan, Rhodes 2011, Lemma 5: marginalization

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833-862,
Lemma 5: the multispecies coalescent on a species tree, restricted to a set of taxa, is the
multispecies coalescent on the species tree restricted to that set. Proved by the theorem
`Allman2011.lemma5` of lean4-allman2011.
-/

@[expose] public section

namespace External.Allman2011

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Marginalization** (`allman2011:lem:margin`, Allman, Degnan, Rhodes 2011, Lemma 5). For a
nonempty set `S` of taxa and an unrooted tree `T'` on `S`, the probability of `T'` under the
multispecies coalescent on the species tree restricted to `S` is the total probability of the
unrooted gene trees on all the taxa whose restriction to `S` is `T'`. -/
theorem lemma5 (σ : SpeciesTree X) (S : Finset X) (hS : S.Nonempty) (T' : Finset (Finset S)) :
    (σ.restrict S hS).unrootedDist id T' =
      ∑ T, if restrictSplits S T = T' then σ.unrootedDist id T else 0 :=
  _root_.Allman2011.lemma5 σ S hS T'

end External.Allman2011
