# Allman, Degnan, Rhodes 2011

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the
distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833-862,
[doi:10.1007/s00285-010-0355-7](https://doi.org/10.1007/s00285-010-0355-7).

## The statement

`External.Allman2011.lemma5` (Lemma 5 of the source): for a nonempty set `S` of taxa, the
distribution of the unrooted gene trees on `S` under the multispecies coalescent on the species tree
restricted to `S` is the distribution of the restrictions to `S` of the unrooted gene trees on all
the taxa.

## How the paper uses it

Mirarab et al. 2014 do not cite it. The proof of Theorem 2 applies Degnan's four-taxon statement
(`Astral/External/Degnan2013/`) to "each quartet topology induced by the species tree", that is, to
the gene trees restricted to each set of four species, whose distribution is the four-taxon
multispecies coalescent on the restricted species tree by this lemma
(`Astral.sum_displays_eq_restrict`, used by `Astral.quartet_prob_lt`).

## The proof

The theorem `Allman2011.lemma5` of lean4-allman2011, by the source's argument: prune the species
tree to `S` (the coalescent of the lineages of `S` on the species tree is the coalescent on the
restricted species tree, `Phylogenetics.SpeciesTree.rootedDist_restrict`), then drop the lineages
outside `S`.
