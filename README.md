# ASTRAL (Mirarab et al. 2014), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-astral/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-astral/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Siavash Mirarab, Rezwana Reaz, Md. Shamsuzzoha
Bayzid, Théo Zimmermann, M. Shel Swenson and Tandy Warnow (2014), "ASTRAL: genome-scale
coalescent-based species tree estimation", Bioinformatics 30(17), i541-i548,
[doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462), with its
Supplementary Material. ASTRAL estimates a species tree from gene trees: it looks for the binary
tree, with bipartitions from a given set `X`, that shares the most quartet trees with the gene trees
(MQSST), by a dynamic program over clusters. The paper proves that the dynamic program solves the
problem in polynomial time (Theorem 1) and that ASTRAL is statistically consistent under the
multispecies coalescent (Theorem 2).

Every mathematical claim of the paper and of its supplement is formalized and proved, by the paper's
own arguments. The NP-hardness of MQSST, which the paper cites, is proved by Lafond and
Scornavacca's polynomial-time reduction from Cyclic Ordering, which Galil and Megiddo proved
NP-complete (below). The results that the proofs take from other works are proved too. The paper
belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in
the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Section 2: MQSST, the default mode and the exact version | Proved, with MQSST read over binary trees (E3) |
| Section 2: the quartet trees of a node, the recursion, the final score, the median tree | Proved, the median tree read over binary trees (E8) |
| Theorem 1: ASTRAL solves MQSST; `O(n²x²k)`, and `O(n⁴k³)` in default mode | Proved, the running times as counts of operations; under the hypothesis that some binary tree draws from `X` (E5) |
| Theorem 2: statistical consistency, exact and in default mode | Proved, for binary species trees (E6) |
| Supplement, Section 1: Lemma 1, `F(a, b, c)`, `C(A)`, `QI`, `W(N)`, Theorem 1 and Corollary 1 | Proved; the descriptions of "mapped" and of `QI` refuted (E4, E9) |
| Section 2: "This optimization problem is NP-hard" | Proved for the decision version of the exact problem, with polynomial time on multi-tape Turing machines (below) |
| Sections 3 and 4: experiments | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/Astral/Challenge.lean`](palomar/Astral/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 ✓ | [`Astral.theorem1`](Astral/Approach/Theorem1.lean#L38) | If some binary tree draws its bipartitions from `X`, ASTRAL returns a tree, and every tree it can return, whatever the rule for breaking ties, is an optimal solution of MQSST. |
| Theorem 1, running time ✓ | [`Astral.theorem1_time`](Astral/Approach/RunningTime.lean#L277) | At most `18 n² x² k` operations, for `k ≥ 1` binary gene trees. |
| Theorem 1, default mode ✓ | [`Astral.theorem1_default`](Astral/Approach/RunningTime.lean#L285) | With the bipartitions of the gene trees, `x ≤ 2nk` and at most `72 n⁴ k³` operations. |
| Exact version | [`Astral.exact_version`](Astral/Approach/Theorem1.lean#L137) | With all bipartitions, every tree ASTRAL can return has the largest score among all binary trees. |
| Theorem 2 ✓ | [`Astral.theorem2_exact`](Astral/Approach/Theorem2.lean#L332) | For a binary species tree and independent gene trees under the multispecies coalescent, the probability that ASTRAL run exactly returns the unrooted species tree tends to 1. |
| Theorem 2 ✓ | [`Astral.theorem2_default`](Astral/Approach/Theorem2.lean#L356) | The same in default mode. |
| Supplement, Lemma 1 | [`Astral.lemma1`](Astral/Approach/Tripartitions.lean#L167) | Each quartet tree `x₁x₂\|y₁y₂` induced by a tree maps to exactly two of its nodes. |
| Section 2, the recursion | [`Astral.astralValue_eq_sup_nodeCount`](Astral/Approach/Recursion.lean#L655) | `C(A)` is the largest total support of a rooted binary tree on `A` with clusters in `X*`. |
| Section 2, the final score | [`Astral.final_score`](Astral/Approach/Recursion.lean#L730) | `C(S)` is twice the score of the tree that backtracking produces. |
| Supplement, the weights | [`Astral.supp_W`](Astral/Approach/Weights.lean#L749) | `W(N) = Σ_g Σ_{M ∈ Tri(g)} QI(N, M)` for binary gene trees. |
| Section 2, NP-hardness | [`Astral.mqsst_npHard`](Astral/Approach/NPHard.lean#L375) | The decision version of MQSST with all bipartitions, with instances encoded in binary, is NP-hard. |
| Section 2, the median tree | [`Astral.median_iff`](Astral/Approach/Median.lean#L55), [`Astral.median_consistent`](Astral/Approach/Median.lean#L103) | MQSST is a median tree problem, and the median tree is consistent. |

The Challenge also compares [`AstralChallenge.exists_isMSCSample`](palomar/Astral/Challenge.lean#L418) (independent gene trees under the
multispecies coalescent exist), [`AstralChallenge.rootedDist_three`](palomar/Astral/Challenge.lean#L425) (the model gives the known
probabilities of rooted gene trees on three taxa) and [`AstralChallenge.returns_of_forall_eq`](palomar/Astral/Challenge.lean#L432) (if
every gene tree is the same binary tree, ASTRAL returns it), which tie the Challenge's definitions to
known values.

## The NP-hardness of MQSST

The paper cites the NP-hardness of the problem (E1). Its proof is Lafond and Scornavacca's
(Theoretical Computer Science 2019, Theorem 1): a polynomial-time reduction from Cyclic Ordering to
the decision version of MQSST with all bipartitions, which they call Weighted Quartet Consensus.

```lean
theorem Astral.mqsst_npHard : Cslib.Complexity.NPHard Astral.encMQSST Astral.mqsst
```

- The problem, [`Astral.mqsst`](Astral/Approach/NPHard.lean#L54): an instance is the number of species, the gene trees, each the list
  of the sides of its splits, and a threshold, encoded in binary ([`Astral.encMQSST`](Astral/Approach/NPHard.lean#L38)); it belongs to
  the problem when the gene trees are unrooted trees on the species and some binary tree has score
  at least the threshold.
- The reduction's correctness, for the paper's score ([`Astral.cyclicOrdering_iff`](Astral/Approach/Hardness.lean#L62), from
  [`External.LafondScornavacca2019.reduction`](Astral/External/LafondScornavacca2019/Reduction.lean#L200)), with the outer trees `W` and `Z` rooted
  caterpillars. The proof bounds the score of every tree directly, without their lemma that
  optimal trees are augmented caterpillars (the report, Section 11).
- The construction, computed on lists and proved to run in polynomial time
  ([`External.LafondScornavacca2019.computableInPolyTime_toInstance`](Astral/External/LafondScornavacca2019/PolyTime.lean#L245)), with the source's threshold
  in closed form ([`External.LafondScornavacca2019.bCount_eq`](Astral/External/LafondScornavacca2019/Threshold.lean#L92)).
- The NP-completeness of Cyclic Ordering (Galil and Megiddo 1977,
  [`External.GalilMegiddo1977.cyclicOrdering_npComplete`](Astral/External/GalilMegiddo1977/NPComplete.lean#L22)), from the package
  [lean4-complexity](https://github.com/vltanh/lean4-complexity), which proves it by their
  arguments on the polynomial-time computation, NP and Cook–Levin theorem of the
  [CSLib frontier library](https://github.com/cslib-community/cslib-frontier).

## What the audit found

| | Finding |
| --- | --- |
| E3 | Read over all trees, Theorem 1 is false: on five species, a tree with a polytomy drawing from `X` scores 3 and ASTRAL returns a binary tree scoring 1 ([`Astral.mqsst_not_optimal_of_nonbinary`](Astral/Approach/Nonbinary.lean#L106)). MQSST is read over binary trees, as the rest of the paper does. |
| E1 | The cited work does not prove the NP-hardness of the problem; the first proof is Lafond and Scornavacca's (arXiv 2016, CPM 2017). |
| E6, E8 | Theorem 2 needs a binary species tree, and the median tree must be binary: over all trees a tree with no nontrivial split violates no quartet tree. |
| E5 | Theorem 1 needs a binary tree drawing its bipartitions from `X`; otherwise MQSST has no solution. |
| E10 | With `C(A)` defined, as in the supplement, over all rooted trees, the best score is not half of `C(S)`; the recursion computes the maximum over trees with clusters in `X*`, for which it is. |
| E2 | The weight formula needs binary gene trees; Theorem 1's optimality does not. |
| E4, E9 | The descriptions of the weights, of `QI` and of "mapped" do not match what the formulas compute; the formulas, and the weight formula, are right. |
| E7 | Theorem 2's sketch asserts the unique maximum without the step that gives it; the step holds. |

The full list, with the use of cited results, is in [REPORT.md](docs/Astral/REPORT.md). Every formal
proof follows the paper's argument; the route check records two uses of results that the paper
leaves implicit ([REPORT.md](docs/Astral/REPORT.md), Section 7).

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the libraries it
  requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists the results
  from prior work that each result uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites
  ([`docs/Astral/paper_routes.tsv`](docs/Astral/paper_routes.tsv), written from the text, since the paper has no TeX source).
- Comparator accepts the Solution under the Lean and NanoDa kernels.
- AI agents reviewed the statements against the paper before the proofs, and the proofs against the
  paper's arguments afterwards. No person has reviewed the formalization yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Finite sets, probability, the strong law of large numbers |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | Trees as split families and hierarchies, quartet trees, the multispecies coalescent, ASTRAL's recursion and backtracking |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) | The hub's library of species tree estimation |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011) | Allman, Degnan, Rhodes 2011: the four-taxon gene tree probabilities and the marginalization of the coalescent |
| [lean4-complexity](https://github.com/vltanh/lean4-complexity) | Galil, Megiddo 1977: Cyclic Ordering is NP-complete |
| [CSLib frontier library](https://github.com/cslib-community/cslib-frontier) (through lean4-complexity) | Polynomial time on multi-tape Turing machines, NP, polynomial-time reductions |

## Palomar

[`palomar/Astral/`](palomar/Astral) holds the submission: [`Challenge.lean`](palomar/Astral/Challenge.lean) (the statements, in Mathlib's vocabulary,
with the definitions copied from [`Astral/Defs.lean`](Astral/Defs.lean)), [`Solution.lean`](palomar/Astral/Solution.lean) (their proofs, from the
library, through [`Astral/Bridge.lean`](Astral/Bridge.lean)) and [`comparator.json`](palomar/Astral/comparator.json). To compare them:

```sh
lake env lake comparator --config=palomar/Astral/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Astral/paper_routes.tsv --accept docs/Astral/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The audit reads every module of the required
libraries: build them first (`lake build Phylogenetics PhyloSpeciesTree Allman2011 Complexity`).

## Layout

| Path | Holds |
| --- | --- |
| [`Astral/Approach/`](Astral/Approach) | The paper's results: MQSST, the tripartitions and Lemma 1, the weights, the recursion, Theorem 1 and the running times, the coalescent, Theorem 2, the median tree, the counterexamples, the NP-hardness |
| [`Astral/External/`](Astral/External) | The results the paper takes from other works, proved ([README](Astral/External/README.md)) |
| [`Astral/Basic/`](Astral/Basic) | General lemmas on finite sets ([README](Astral/Basic/README.md)) |
| [`Astral/Defs.lean`](Astral/Defs.lean), [`Astral/Bridge.lean`](Astral/Bridge.lean) | The Challenge's definitions in Mathlib's vocabulary, and their agreement with the library's |
| [`palomar/Astral/`](palomar/Astral) | The Palomar submission |
| [`docs/Astral/`](docs/Astral) | The audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | The audit, the route check, the documentation checks |

## Related work and credits

- The problem that Theorem 1's dynamic program solves, quartet optimization with the splits drawn
  from a given set, and its use with the splits and quartet frequencies of the input trees, are in
  Bryant and Steel, "Constructing optimal trees from quartets", J. Algorithms 38 (2001) 237-259,
  which the paper does not cite. The problem without the constraint, posed as the median tree
  problem for the quartet distance by Bansal, Dong and Fernández-Baca (2011), was proved NP-hard by
  Lafond and Scornavacca (arXiv 2016, CPM 2017). The paper's place in the literature, and what could come next:
  [REPORT.md](docs/Astral/REPORT.md), Sections 10 and 11.
- The formalization was written by AI agents (Claude Opus 5.5, in Claude Code), at the request of
  The-Anh Vu-Le, following the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) procedure; no person has
  reviewed the proofs yet. How it was made: [CREDITS.md](docs/Astral/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
