# Degnan 2013

J. H. Degnan, *Anomalous unrooted gene trees*, Systematic Biology 62 (2013) 574–590,
[doi:10.1093/sysbio/syt023](https://doi.org/10.1093/sysbio/syt023).

## The statement

`External.Degnan2013.unrootedDist_lt_matching`: for a binary species tree on four taxa, under the
multispecies coalescent with one lineage per taxon, the unrooted gene tree topology that matches the
species tree is strictly more probable than every other unrooted topology. Degnan states it in the
Introduction: on four taxa, "taking the most frequently occurring unrooted gene-tree topology is a
consistent estimator of the unrooted species-tree topology".

## How the paper uses it

Mirarab et al. 2014, proof of Theorem 2: "Unrooted quartet trees do not have anomaly zones (Degnan,
2013); therefore, given a large enough number of gene trees, each quartet topology induced by the
species tree will have higher probability than either of the two alternative topologies". The
paper applies it to the four-taxon species tree that the species tree induces on each set of four
species, through the marginalization of the multispecies coalescent, which it leaves implicit
(`Astral.quartet_prob_lt`).

## The proof

Degnan argues from rooted gene trees: on four taxa the most probable rooted gene tree has the
unrooted topology of the species tree. That alone does not compare unrooted probabilities, which
are sums over rootings. The proof here uses the probabilities of the unrooted gene trees on four
taxa from Allman, Degnan, Rhodes, *Identifying the rooted species tree from the distribution of
unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011), Section 4.1, from
lean4-allman2011: `1 - (2/3) e^{-t}` for the matching quartet tree, `(1/3) e^{-t}` for each of the
two others, where `t > 0` is the length of the internal edge, and `0` for the star tree and every
family that is not a tree. Since `e^{-t} < 1`, the first is the largest.
