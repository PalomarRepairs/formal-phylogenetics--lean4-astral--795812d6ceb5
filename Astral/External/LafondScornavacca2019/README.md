# Lafond, Scornavacca 2019

M. Lafond, C. Scornavacca, *On the Weighted Quartet Consensus problem*, Theor. Comput. Sci. 769
(2019) 1-17, [doi:10.1016/j.tcs.2018.10.005](https://doi.org/10.1016/j.tcs.2018.10.005); an
earlier version in CPM 2017, [arXiv:1610.00505](https://arxiv.org/abs/1610.00505). The paper
`lafond2019` of the catalog of lean4-phylo-combinatorics.

## The statements

- [`External.LafondScornavacca2019.isCyclic_iff`](Construction.lean#L38) (Lemma 1, `lafond2019:lem:triples-to-pairs`): a
  linear ordering satisfies a triple `(a, b, c)` of distinct elements if and only if exactly two
  of `a < b`, `b < c`, `c < a` hold in it.
- [`External.LafondScornavacca2019.reduction`](Reduction.lean#L200) (the correctness of the reduction in the proof of
  Theorem 1, `lafond2019:thm:np-hard`): from an instance of Cyclic Ordering with `m` triples of
  distinct elements on `n` elements, the reduction builds, for each triple, six `(W, Z)`-augmented
  caterpillars (`geneTree`, binary trees by `isBinaryTree_geneTree`), with `W` and `Z` on
  `N > 6mn⁴` leaves; the instance is satisfiable exactly when some binary tree shares at least
  `threshold n m N` quartet trees, with multiplicity, with them.
- [`External.LafondScornavacca2019.computableInPolyTime_toInstance`](PolyTime.lean#L245) (the claim in the proof of
  Theorem 1 that the construction runs in polynomial time, `lafond2019:polytime`): the
  construction, on an instance given by its triples of natural numbers in binary, renamed to
  elements below `3m`, computes the leaves, the gene trees as lists of the sides of their splits,
  and the threshold, in polynomial time on multi-tape Turing machines.

## How the paper uses it

Mirarab et al. 2014 state that MQSST is NP-hard and cite Jiang, Kearney and Li 2001, whose problem
takes quartet topologies as input (the report, E1). The NP-hardness of the problem with gene trees
as input is Lafond and Scornavacca's Theorem 1. [`Astral.cyclicOrdering_iff`](../../Approach/Hardness.lean#L62)
([`Astral/Approach/Hardness.lean`](../../Approach/Hardness.lean)) states the reduction for the
paper's objective, [`Astral.score`](../../Approach/MQSST.lean#L61), through [`Astral.score_geneTrees`](../../Approach/Hardness.lean#L33), and [`Astral.mqsst_npHard`](../../Approach/NPHard.lean#L375)
([`Astral/Approach/NPHard.lean`](../../Approach/NPHard.lean)) composes the reduction with the
NP-completeness of Cyclic Ordering ([`../GalilMegiddo1977`](../GalilMegiddo1977)).

## The proof

The source's construction and counts, with these changes (the docstring of `reduction`):

- `W` and `Z`, which the source allows to have any topology and `(nm)¹⁰⁰` leaves, are here rooted
  caterpillars on `N` leaves, with `N > 6mn⁴`.
- For the converse, the source's Lemma 3 (every optimal tree is a `(W, Z)`-augmented caterpillar,
  proved in its Section 3) is not used. For any binary tree `M` and leaves `w` of `W` and `z` of `Z`,
  the relation "`M` displays `wx|yz`" is a strict partial order on the elements (`rel_asymm`,
  `rel_trans`). If no ordering satisfies the triples, a linear extension of it (Szpilrajn,
  `exists_equiv_lt_of_strictOrder`) and Lemma 1 give a triple with at most one pair in the order,
  which is the step the source makes along the caterpillar. The quartet trees with two leaves of `W`
  or of `Z` that `M` shares with a gene tree are at most those of the gene tree (`card_B_le`).
- The source defines the threshold through `K_wz = 6m|B(T)|`, a count of quartet trees. A binary
  tree displays one quartet tree on each set of four leaves, so `|B(T)|` counts the sets of four
  leaves with two leaves of `W` or two of `Z`, which has a closed form (`bCount_eq`); the
  construction computes it.

The modules: [`Caterpillar.lean`](Caterpillar.lean), the augmented caterpillars as split families
and their quartet trees; [`Construction.lean`](Construction.lean), Lemma 1, the gene trees and the
three kinds of quartet trees; [`Counting.lean`](Counting.lean), the counts of each kind;
[`Reduction.lean`](Reduction.lean), the partial order and Theorem 1; [`Threshold.lean`](Threshold.lean), the closed
form of `|B(T)|`; [`PolyTime.lean`](PolyTime.lean), the construction computed, in polynomial time.
