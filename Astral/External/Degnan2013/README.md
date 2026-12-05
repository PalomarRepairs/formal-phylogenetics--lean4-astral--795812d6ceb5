# Degnan 2013

J. H. Degnan, *Anomalous unrooted gene trees*, Systematic Biology 62 (2013) 574–590,
[doi:10.1093/sysbio/syt023](https://doi.org/10.1093/sysbio/syt023).

## The statement

[`External.Degnan2013.unrootedDist_lt_matching`](FourTaxa.lean#L117): for a binary species tree on four taxa, under the
multispecies coalescent with one lineage per taxon, the unrooted gene tree topology that matches the
species tree is strictly more probable than every other unrooted topology: there is no anomalous
unrooted gene tree on four taxa. Degnan states it in the Introduction (p. 574): "taking the most
frequently occurring unrooted gene-tree topology is a consistent estimator of the unrooted
species-tree topology when there are only four species".

## How the paper uses it

Mirarab et al. 2014, proof of Theorem 2: "Unrooted quartet trees do not have anomaly zones (Degnan,
2013); therefore, given a large enough number of gene trees, each quartet topology induced by the
species tree will have higher probability than either of the two alternative topologies". The
introduction cites the same fact from Allman, Degnan, Rhodes 2011 and Degnan 2013. The paper
applies it to the four-taxon species tree that the species tree induces on each set of four
species, through the marginalization of the multispecies coalescent, which it leaves implicit
([`Astral.quartet_prob_lt`](../../Approach/Coalescent.lean#L288), and [`Astral/External/Allman2011/`](../Allman2011)).

## The proof

Degnan argues from rooted gene trees: on four taxa the most probable rooted gene tree has the
unrooted topology of the species tree. That alone does not compare the probabilities of unrooted
topologies, which are sums over rootings. The proof here is the argument of Allman, Degnan, Rhodes, *Identifying the rooted species tree from the distribution of
unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011), Section 4.1, who state the fact:
the unrooted gene trees on four taxa have probabilities `1 - (2/3) e^{-t}` for the matching quartet
tree and `(1/3) e^{-t}` for each of the two others, where `t > 0` is the length of the internal edge,
and `0` for the star tree and every family that is not a tree. Since `e^{-t} < 1`, the first is the
largest. The probabilities are those of lean4-allman2011 ([`Allman2011.four_unrootedDist_of_mem`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78/Allman2011/FourTaxa/Analysis.lean#L299),
[`Allman2011.four_unrootedDist_of_ne_of_isBinary`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78/Allman2011/FourTaxa/Analysis.lean#L307), [`Allman2011.four_unrootedDist_eq_zero`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78/Allman2011/FourTaxa/Analysis.lean#L176)).
