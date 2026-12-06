# Audit of the paper and the formalization

Paper: S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL:
genome-scale coalescent-based species tree estimation*, Bioinformatics 30(17) (2014) i541-i548
(ECCB 2014), [doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462),
with its Supplementary Material. The paper has no public TeX source: the audit was made against the
published text and the supplement's PDF. Section, theorem and lemma numbers are the paper's; the
supplement's are prefixed "Supplement".

Status of the formalization:

- Every mathematical claim of Section 2 ("Approach") and of the supplement's Section 1 ("ASTRAL
  Details") is stated and proved: Lemma 1, the count `F(a, b, c)` of the quartet trees at a node,
  what the recursion computes, the final score, the weight formula `W(N) = Σ_g Σ_M QI(N, M)`,
  Theorem 1 with its running times (as counts of operations), the supplement's Theorem 1 and
  Corollary 1, Theorem 2 in the exact version and in default mode, the remarks on the median tree
  and on the bipartitions of the default mode, and the NP-hardness of the problem, which the paper
  cites, for its decision version with polynomial time on multi-tape Turing machines.
- The results that the proofs take from other works are proved (Section 2): Degnan's absence of
  anomalous unrooted gene trees on four taxa, from the four-taxon probabilities of Allman, Degnan
  and Rhodes 2011, and the marginalization of the multispecies coalescent (their Lemma 5), from the
  formalization of that paper, lean4-allman2011. So are the results behind the NP-hardness of the
  problem: Lafond and Scornavacca's reduction from Cyclic Ordering, its computation in polynomial
  time, and the NP-completeness of Cyclic Ordering (Galil and Megiddo 1977), from the package
  lean4-complexity.
- `lake build` succeeds with no `sorry` outside the Challenge's statements, no
  `axiom` and no `native_decide`; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library,
  and of the libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The main results are restated in Mathlib's vocabulary in [`palomar/Astral/Challenge.lean`](../../palomar/Astral/Challenge.lean) and proved
  in [`palomar/Astral/Solution.lean`](../../palomar/Astral/Solution.lean); Comparator accepts the Solution under the Lean and NanoDa
  kernels.
- Statements of the paper that are false as written are formalized in corrected form: Theorem 1
  read over all trees (E3, with a counterexample proved in Lean) or when no binary tree draws its
  bipartitions from `X` (E5); Theorem 2 for nonbinary species trees (E6); the median tree over all
  trees (E8); the weight formula for nonbinary gene trees (E2). The supplement's descriptions of the
  weights and of "mapped" do not say what its formulas compute (E4, E9); the formulas are proved,
  and the descriptions refuted in Lean.
- Every formal proof follows the paper's argument. The route check records two differences: a use of
  the marginalization of the coalescent, which the paper leaves implicit, and a use of the
  correspondence between the supplement's definition of `C` as a maximum and the formalization's
  recursion (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E3: Theorem 1 is false for MQSST over all trees, which is read over binary trees. E4: the descriptions of the weights and of `QI` count each quartet tree twice; the formulas are right. E8: over all trees, a tree with no nontrivial split is always a median tree. E9: "mapped" by the leaf set alone does not give the weights. E10: with `C(A)` defined over all trees, the best score is not half of `C(S)`. |
| Gaps | E7: Theorem 2's sketch asserts the unique maximum without the step that gives it. E12: the running-time analysis leaves out a term and assumes constant-time lookups. |
| Missing hypotheses | E2: the weight formula needs binary gene trees. E5: Theorem 1 needs a binary tree that draws its bipartitions from `X`. E6: Theorem 2 needs a binary species tree. E12: the running time needs at least one gene tree. |
| Redundant hypotheses | Lemma 1, the count `F(a, b, c)` and the formulas for `QI` and `W(N)` hold more generally than stated (Section 5). |
| Use of cited results | E1: the cited work does not prove the NP-hardness of the problem, which was open until 2017; it is proved here by Lafond and Scornavacca's reduction. Degnan 2013 is applied correctly, through a marginalization the paper leaves implicit. |
| Typos | E11: the displayed recursions omit `A - A' ∈ X*`. E13: names of nodes and sets, a subscript, and two references. |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| No anomalous unrooted gene tree on four taxa: for a binary species tree on four taxa, the matching unrooted gene tree is strictly more probable than every other unrooted topology | Proof of Theorem 2, "Unrooted quartet trees do not have anomaly zones (Degnan, 2013)" | J. H. Degnan, Syst. Biol. 62 (2013) 574-590 | [`External.Degnan2013.unrootedDist_lt_matching`](../../Astral/External/Degnan2013/FourTaxa.lean#L117) | The argument of Allman, Degnan, Rhodes 2011, Section 4.1: the four-taxon unrooted probabilities `1 - (2/3)e^{-t}` against `(1/3)e^{-t}`, from lean4-allman2011. Degnan derives the fact from the most probable rooted gene tree (p. 574), which alone does not compare unrooted probabilities |
| Marginalization: the gene trees restricted to a set of taxa follow the multispecies coalescent on the restricted species tree | Proof of Theorem 2, implicitly: Degnan's statement is applied to each set of four species | E. S. Allman, J. H. Degnan, J. A. Rhodes, J. Math. Biol. 62 (2011) 833-862, Lemma 5 | [`External.Allman2011.lemma5`](../../Astral/External/Allman2011/Lemma5.lean#L27) | The source's argument, in lean4-allman2011 ([`Allman2011.lemma5`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78/Allman2011/Identifiability/Lemma5.lean#L56)) |
| A linear ordering satisfies a triple `(a, b, c)` of distinct elements if and only if exactly two of `a < b`, `b < c`, `c < a` hold in it | The reduction below | M. Lafond, C. Scornavacca, Theor. Comput. Sci. 769 (2019) 1-17, Lemma 1 | [`External.LafondScornavacca2019.isCyclic_iff`](../../Astral/External/LafondScornavacca2019/Construction.lean#L38) | The source's case check |
| The reduction from Cyclic Ordering: an instance with `m` triples on `n` elements is satisfiable exactly when some binary tree shares at least `K_wz + K_out + 4m\|W\|\|Z\|` quartet trees, with multiplicity, with the six augmented caterpillars of each triple | Section 2, the NP-hardness of the problem, which the paper cites from Jiang et al. 2001 (E1); stated for the paper's score in [`Astral.cyclicOrdering_iff`](../../Astral/Approach/Hardness.lean#L62) | Lafond, Scornavacca 2019, the correctness of the reduction in the proof of Theorem 1 | [`External.LafondScornavacca2019.reduction`](../../Astral/External/LafondScornavacca2019/Reduction.lean#L200) | The source's construction and counts, with rooted caterpillars of `N > 6mn⁴` leaves for `W` and `Z`. For the converse, in place of the source's Lemma 3 (every optimal tree is a `(W, Z)`-augmented caterpillar), the relation `wx\|yz` of any tree is a strict partial order, whose linear extensions, one for each pair of leaves `w`, `z`, play the role of the source's ordering (Section 11) |
| The construction of the reduction "can be carried out in polynomial time" | The NP-hardness of the problem, through the reduction | Lafond, Scornavacca 2019, proof of Theorem 1 | [`External.LafondScornavacca2019.computableInPolyTime_toInstance`](../../Astral/External/LafondScornavacca2019/PolyTime.lean#L245) | The construction computed on lists of natural numbers, with the elements renamed below `3m` and the source's threshold, defined through the count `\|B(T)\|`, in closed form ([`External.LafondScornavacca2019.bCount_eq`](../../Astral/External/LafondScornavacca2019/Threshold.lean#L92)), certified with the polynomial-time combinators of the CSLib frontier library; the source gives no argument |
| Cyclic Ordering is NP-complete | The NP-hardness of the problem: Lafond and Scornavacca reduce from it | Z. Galil, N. Megiddo, Theor. Comput. Sci. 5 (1977) 179-182 | [`External.GalilMegiddo1977.cyclicOrdering_npComplete`](../../Astral/External/GalilMegiddo1977/NPComplete.lean#L22) | The source's arguments (Lemma 1, Corollary 2, Theorem 3), in the package [lean4-complexity](https://github.com/vltanh/lean4-complexity); the source's unargued assumption that the clauses have three literals on distinct variables in increasing order is met by reducing from 3-SAT with three distinct variables per clause, NP-complete in the CSLib frontier library, and sorting each clause |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The strong law of large numbers | Theorem 2: frequencies of gene tree topologies converge to their probabilities | `ProbabilityTheory.strong_law_ae_real` (Mathlib), in [`Astral.ae_tendsto_freq`](../../Astral/Approach/Theorem2.lean#L45) |
| A binary tree is determined by its quartet trees | Theorem 2: the maximum of the score is unique | [`Phylogenetics.subset_of_forall_displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Splits.lean#L737) (lean4-phylogenetics), in [`Astral.eq_of_forall_displays`](../../Astral/Approach/Theorem1.lean#L153) |
| The species tree's topology has positive probability as a gene tree | Theorem 2, default mode | [`Phylogenetics.geneTreeDist_pos`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/NMSC/Basic.lean#L75) (lean4-phylogenetics), in [`Astral.pos_prob_matching`](../../Astral/Approach/Theorem2.lean#L222) |
| The multispecies coalescent defines a probability distribution on gene trees | Theorem 2 | [`Allman2011.rootedDist_nonneg`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78/Allman2011/Model.lean#L43), [`Allman2011.rootedDist_sum`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78/Allman2011/Model.lean#L49), [`Allman2011.unrootedDist_nonneg`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78/Allman2011/Model.lean#L55) (lean4-allman2011) |
| Independent copies of a random gene tree exist | Theorem 2's model ([`Astral.IsMSCSample`](../../Astral/Approach/Coalescent.lean#L47)) | `MeasureTheory.Measure.infinitePi` (Mathlib), in [`Astral.exists_isMSCSample`](../../Astral/Approach/Coalescent.lean#L60) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Degnan 2013 | Proof of Theorem 2 | Correct. Degnan's statement is about four-taxon species trees; the paper applies it to the quartets of a larger species tree, which needs the marginalization of the coalescent (Allman et al. 2011, Lemma 5) and that the restriction of a binary species tree is binary. Both hold and are proved. |
| Jiang, Kearney, Li 2001 | Section 2, the NP-hardness of the problem | Not used in a proof. It does not prove the claim: see E1. |

Citations that only give context: Hallett and Lagergren 2000 and Yu, Warnow, Nakhleh 2011 (the
dynamic program is "similar" to theirs); the work on incomplete lineage sorting, anomaly zones and
other species tree methods in the Introduction; the experimental studies of Sections 3 and 4.

## 3. Errors and gaps in the paper

### E1. Section 2, "This optimization problem is NP-hard (Jiang et al., 2001)"

The problem is MQSST with all bipartitions: a binary tree sharing the most quartet trees with the
gene trees, each counted as often as gene trees induce it; Bansal, Dong and Fernández-Baca (2011)
pose it as the median tree problem for the quartet distance, and Lafond and Scornavacca call it
Weighted Quartet Consensus. The cited paper, Jiang, Kearney, Li (SIAM J. Comput. 30 (2001)
1942-1961), proves Maximum Quartet Consistency NP-complete for complete sets of quartet topologies
(its Section 4), and recalls that it is NP-hard for incomplete sets and MAX-SNP-hard with weights;
the input of that problem is a set of quartet topologies, one on each set of four taxa, not the
quartet trees of gene trees with their multiplicities. Its Section 5 defines the quartet consensus
problem, which is the paper's, and solves it with its approximation scheme when the number of trees
is constant; it does not prove it hard. Bryant and Steel (J. Algorithms 38 (2001) 237-259) note that
quartet optimization with arbitrary weights is NP-hard by a reduction from quartet compatibility,
which does not cover weights given by trees on all the species. Bansal, Dong and Fernández-Baca
conjecture that the problem is NP-hard, and so does Mirarab's thesis (2015). Lafond and Scornavacca
(arXiv 2016; CPM 2017; Theor. Comput. Sci. 769 (2019) 1-17) state that its complexity "has remained
open since it was posed in 2008", and prove it NP-hard by a reduction from Cyclic Ordering, already
for binary input trees.

The claim is true, but the cited work does not prove it; the first proof is Lafond and
Scornavacca's. It is proved here by their reduction, for the decision version of the exact problem
([`Astral.mqsst_npHard`](../../Astral/Approach/NPHard.lean#L375)): the reduction's correctness for the paper's score
([`Astral.cyclicOrdering_iff`](../../Astral/Approach/Hardness.lean#L62)), its computation in polynomial time, and the NP-completeness of Cyclic
Ordering (Section 2).

### E2. Section 2, the input of MQSST: "set `T` of unrooted gene trees"

The gene trees need not be binary in the statement of MQSST, but the computation of the weights
assumes they are: Lemma 1 is for "an unrooted fully resolved (i.e., binary) tree", and the weight
formula sums `QI(N, M)` over "the set of tripartitions of a gene tree". At a node of degree four or
more there is no tripartition, and the quartet trees that map to it are in no term of the formula.
For example, on five species, the gene tree with the one nontrivial split `ab|cde` induces `ab|cd`,
`ab|ce` and `ab|de`; the first two are associated with `N = ({a, b}|{c}|{d, e})` and the third is
not, so `W(N) = 2`. Its only node of degree three is `({a}|{b}|{c, d, e})`, and
`QI(N, ({a}|{b}|{c, d, e})) = 0`: every term of the formula has a factor `|A_i ∩ B_j| = 0`. Theorem
1's optimality does not need binary gene trees: the weights `W` are defined from the quartet trees of
the gene trees, whatever their shape.

In the formalization, [`Astral.theorem1`](../../Astral/Approach/Theorem1.lean#L38) takes any list of gene trees; the weight formula
([`Astral.supp_W`](../../Astral/Approach/Weights.lean#L749)) and the running times ([`Astral.supp_theorem1`](../../Astral/Approach/RunningTime.lean#L158)) take binary gene trees.

### E3. Section 2, the output of MQSST: "tree `T` on species set `S` that draws its bipartitions from `X`"

Read over all trees, Theorem 1 is false. On five species `a, b, c, d, e`, take
`X = {trivial bipartitions, ab|cde, ac|bde, ace|bd}` and the single gene tree `ab|cde, abc|de`, whose
quartet trees are `ab|cd`, `ab|ce`, `ab|de`, `ac|de` and `bc|de`. The tree with the one nontrivial
split `ab|cde` draws its bipartitions from `X` and has score 3. Since `ab|cde` is incompatible with
both `ac|bde` and `ace|bd`, the only binary tree that draws from `X` is `ac|bde, ace|bd`, with score
1, and ASTRAL returns it. The formalization proves the scores and that every tree ASTRAL can return
has score 1 ([`Astral.mqsst_not_optimal_of_nonbinary`](../../Astral/Approach/Nonbinary.lean#L106)). Section 2 speaks of "a given unrooted binary
tree `T`", the dynamic program builds binary trees, and the experiments compare binary trees: MQSST
is read over binary trees ([`Astral.IsMQSSTOptimal`](../../Astral/Approach/MQSST.lean#L66)), and Theorem 1 holds in that reading.

### E4. Section 2, "The weight of a tripartition is calculated by counting the number of quartet trees mapped to each node of each gene tree that is also mapped to that tripartition"; Supplement, page 4, "`QI(M, M')` denote the number of quartet trees that map to both tripartitions `M` and `M'`"

Read literally, both sentences count each quartet tree of a gene tree once at each of the two nodes
it maps to (Lemma 1), so twice. The supplement's formula
`QI(M, M') = Σ F(n_{1σ(1)}, n_{2σ(2)}, n_{3σ(3)})`, over the six bijections `σ`, counts something
else: the quartet trees that map to both with the same pair of leaves inside one side of each
([`Astral.qi_eq_card`](../../Astral/Approach/Weights.lean#L600)). For the two nodes `({a, b}|{c}|{d})` and `({a}|{b}|{c, d})` of the tree `ab|cd`,
the quartet tree `ab|cd` maps to both, and `QI` is 0 ([`Astral.qi_ne_card_anchoredAt_both`](../../Astral/Approach/Weights.lean#L638)). With the
formula, each quartet tree is counted at exactly one of its two nodes, and the weight formula
`W(N) = Σ_g Σ_{M ∈ Tri(g)} QI(N, M)` holds ([`Astral.supp_W`](../../Astral/Approach/Weights.lean#L749), for binary gene trees: E2). The
descriptions are wrong; the formulas are right.

### E5. Theorem 1: "ASTRAL finds an optimal solution to MQSST"

MQSST has a solution only if some binary tree draws its bipartitions from `X`; otherwise the dynamic
program has no tree to return. With `X` holding only the trivial bipartitions of four or more
species, no binary tree draws from `X`. The theorem holds under this hypothesis, which the default
mode satisfies as soon as one gene tree is binary, and the exact version as soon as there is one
species ([`Astral.exact_version`](../../Astral/Approach/Theorem1.lean#L137)). The formalization states it (`hfeas` in [`Astral.theorem1`](../../Astral/Approach/Theorem1.lean#L38)) and
proves that ASTRAL then returns a tree.

### E6. Theorem 2: "ASTRAL is a statistically consistent estimator of the species tree topology"

ASTRAL returns binary trees, so it cannot estimate a species tree with a polytomy: the theorem needs
a binary species tree. The formalization assumes it (`σ.IsBinary` in [`Astral.theorem2_exact`](../../Astral/Approach/Theorem2.lean#L332) and
[`Astral.theorem2_default`](../../Astral/Approach/Theorem2.lean#L356)).

### E7. Proof of Theorem 2, "for every quartet `q` and every possible tree `T`, `w_T(q, T*) ≥ w_T(q, T)` with high probability. By extension, ... the score `C_T(T)` attains its (unique) maximum value when `T = T*` with high probability"

The sketch has the strict inequality one sentence earlier: each quartet topology of the species tree
has higher probability than either alternative, "and hence appear[s] with greater frequency". It
then passes to weak inequalities, which give only that `T*` attains the maximum, and asserts
uniqueness without the step that gives it: any binary tree `T ≠ T*` misses a quartet tree of `T*`, and
loses a strictly positive amount there. The result holds. The formalization proves the strict margin
([`Astral.ae_eventually_margin`](../../Astral/Approach/Theorem2.lean#L153)) and the unique maximum from it, through the fact that a binary tree is
determined by its quartet trees ([`Astral.score_lt_of_margin`](../../Astral/Approach/Theorem2.lean#L179), [`Astral.unique_max`](../../Astral/Approach/Theorem2.lean#L297)).

### E8. Section 2, the median tree: "we would seek a species tree that has a minimum total distance to the input gene trees, where the distance is the number of quartet trees that it violates. Then, Theorem 2 asserts that the median tree (under this definition) is a statistically consistent estimator of the species tree"

Over all trees, a tree with no nontrivial split violates no quartet tree: it is always a median
tree, and the claim fails. Over binary trees, as for MQSST (E3), the distance is the number of
quartet trees of the gene trees minus the score, so the median tree is the MQSST optimum
([`Astral.median_iff`](../../Astral/Approach/Median.lean#L55)), and it is consistent ([`Astral.median_consistent`](../../Astral/Approach/Median.lean#L103)).

### E9. Supplement, page 3: "We consider a quartet tree to be mapped to a tripartition `(A|B|C)` if and only if two of its leaves are in one side, and each of the other two leaves are in different sides"

This definition depends only on the four leaves, not on the topology of the quartet tree. For a
quartet tree induced by a binary tree, at the nodes of that tree, it agrees with the mapping of
Lemma 1 ([`Astral.isMappedByLeafSet_iff`](../../Astral/Approach/Tripartitions.lean#L545)). For the weights `W(N)`, which compare the quartet trees of
the gene trees with the tripartitions of a candidate species tree, it does not: `ac|bd` is mapped by
its leaf set to the tripartition `({a, b}|{c}|{d})` of the tree `ab|cd`, which does not induce it
([`Astral.isMappedByLeafSet_not_isAnchoredAt`](../../Astral/Approach/Tripartitions.lean#L652)). With this reading, `W(N)` would be
`k · F(|A|, |B|, |C|)` for `k` binary gene trees, whatever their topologies. The main text uses the
topology ("the number of quartet trees ... that would be satisfied by any species tree that includes
that tripartition"), and the formula for `W(N)` counts with it (E4); the formalization defines the
mapping with it ([`Phylogenetics.IsAnchoredAt`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L53)).

### E10. Supplement, page 3, "`C(A) = max_{T_A} Σ_{q ∈ I} c(q, T_A)` ... where `T_A` is a rooted binary tree on taxon set `A`", and page 5, "the best MQSST score that can be achieved is half of `C(S)`"

The definition maximizes over all rooted binary trees on `A`, while the recursion maximizes over those
whose clusters lie in `X*`. With `C` as defined, the sentence of page 5 is false when `X` does not hold
every bipartition: in the instance of E3, the gene tree is itself a binary tree with score 5, so
`C(S) = 10`, while the best score of a binary tree drawing from `X` is 1. What the recursion computes is
the maximum over the trees with clusters in `X*` ([`Astral.astralValue_eq_sup_nodeCount`](../../Astral/Approach/Recursion.lean#L655)), and for it
the sentence holds ([`Astral.mqsst_score_eq_half`](../../Astral/Approach/Recursion.lean#L788)). With `X` all bipartitions, the two definitions
agree.

### E11. Supplement, page 4, the displayed recursion, and page 5, "`C(S) = max_{S' ⊂ S} [C(S') + C(S - S')]`"

The recursion of page 4 takes the maximum over `A' ⊂ A; A' ∈ X*`, and that of page 5 over all
`S' ⊂ S`. The main text requires both parts to be in `X*` ("dividing each set `A ∈ X*` into `A'` and
`A - A'` (each of which must be in `X*`)"), and Theorem 1 needs it: otherwise the output can have a
cluster whose bipartition is not in `X`. The formalization follows the main text
([`Phylogenetics.astralSplits`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L905)).

### E12. Supplement, Theorem 1, "ASTRAL runs in `O(n²kx²)` time"

The bound needs at least one gene tree: with none, computing the allowed tripartitions still takes
`O(nx²)` time and the recursion `O(x²)`, while `n²kx² = 0`. The total, "`O(x² + n²kx²)`", leaves out
the `O(nx²)` of the first step, which `O(n²kx²)` absorbs when `k ≥ 1`. The `O(1)` operations for each
pair `A' ⊂ A` assume that the value `C(A - A')` and the weight of the tripartition are found in
constant time, which indexes built in the first step allow. The formalization counts the operations
of each step and proves the bounds for `k ≥ 1` ([`Astral.supp_theorem1`](../../Astral/Approach/RunningTime.lean#L158)).

### E13. Typos

- Section 2: the node is named `x` ("given any node `x` of the tree ... Deleting `x`"), then "the
  number of quartets mapped to `u`".
- Section 2: a quartet tree contributes 0 if it "only intersects it with one leaf", for at most one
  leaf (the supplement: `|q ∩ A| ≤ 1`).
- Supplement, page 3: "where `Tri(u) = (A|B|C)` and `a = |A|`, `a = |B|`, `a = |C|`", for
  `a = |A|`, `b = |B|`, `c = |C|`.
- Supplement, page 4: "letting `N` denote the tripartition `(A|A - A'|S - A)`", for
  `(A'|A - A'|S - A)`; and "`M` and `M”`", for `M'`.
- References: Jiang, Kearney, Li is given as "SIAM J. Comput., 30, 1924-1961" with the title
  "... and its applications", for pages 1942-1961 and "... and Its Application"; Degnan and
  Rosenberg (2009, Trends Ecol. Evol.) is given volume 26, for 24.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Section 2 and supplement, the weight formula (E2) | The gene trees are binary | The gene tree `ab\|cde` on five species and `N = ({a, b}\|{c}\|{d, e})`: `W(N) = 2`, the formula gives 0 | [`IsBinaryTree`](../../palomar/Astral/Challenge.lean#L207) for the gene trees in [`Astral.supp_W`](../../Astral/Approach/Weights.lean#L749) and the running times |
| Theorem 1 (E5) | Some binary tree draws its bipartitions from `X` | `X` holding only the trivial bipartitions of four species | `hfeas` in [`Astral.theorem1`](../../Astral/Approach/Theorem1.lean#L38) |
| Theorem 2 (E6) | The species tree is binary | Any species tree with a polytomy: ASTRAL returns binary trees | `σ.IsBinary` in [`Astral.theorem2_exact`](../../Astral/Approach/Theorem2.lean#L332), [`Astral.theorem2_default`](../../Astral/Approach/Theorem2.lean#L356) and [`Astral.median_consistent`](../../Astral/Approach/Median.lean#L103) |
| The median tree (E8) | The median tree is binary | Over all trees, the tree with no nontrivial split has distance 0 | Binary trees in [`Astral.median_iff`](../../Astral/Approach/Median.lean#L55) and [`Astral.median_consistent`](../../Astral/Approach/Median.lean#L103) |
| Supplement, Theorem 1 (E12) | At least one gene tree | No gene tree: the first step still takes `O(nx²)` time | `1 ≤ k` in [`Astral.supp_theorem1`](../../Astral/Approach/RunningTime.lean#L158) and the running times |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Supplement, Lemma 1 | The tree is binary: the statement holds for every unrooted tree that induces the quartet tree, at its nodes of degree three or more | [`Astral.lemma1`](../../Astral/Approach/Tripartitions.lean#L167) takes an unrooted tree |
| The number `F(a, b, c)` of quartet trees at a node | The tree is binary: the count holds at any node with three sides | [`Astral.node_count`](../../Astral/Approach/Tripartitions.lean#L456) takes any family of which `{A, B, C}` is a vertex partition |
| Supplement, `QI(M, M')` | `M` is a tripartition of the species: three pairwise disjoint sets suffice | [`Astral.qi_eq_card`](../../Astral/Approach/Weights.lean#L600) |
| Supplement, `W(N) = Σ_g Σ_M QI(N, M)` | `N` is a tripartition of the species: three pairwise disjoint sets suffice | [`Astral.supp_W`](../../Astral/Approach/Weights.lean#L749) |

## 6. How the formalization reads the paper

- Trees are those of lean4-phylogenetics. An unrooted tree on the species `X` is the set of the
  sides of its splits, trivial ones included ([`Phylogenetics.IsUnrootedTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Defs.lean#L49)); a rooted tree is the
  set of its clusters ([`Phylogenetics.IsHierarchy`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Hierarchy/Defs.lean#L32)). A node of degree three or more of an unrooted
  tree is the partition of the species it induces ([`Phylogenetics.IsVertexPartition`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Splits.lean#L784)): for a binary
  tree, its tripartition ([`Astral.vertices`](../../Astral/Approach/Tripartitions.lean#L41)). A quartet tree is the pair of its cherries
  ([`Phylogenetics.QuartetTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Defs.lean#L67)).
- The gene trees are a list `𝒯 : Fin k → Finset (Finset X)`, so a topology may repeat; the weight
  of a quartet tree is the number of gene trees that induce it ([`Astral.geneWeight`](../../Astral/Approach/MQSST.lean#L57)), and the score
  of a tree the sum of the weights of its quartet trees ([`Astral.score`](../../Astral/Approach/MQSST.lean#L61)).
- MQSST is read over binary trees (E3), and so is the median tree problem (E8). `X*` is the set of
  the sides of the bipartitions of `X` ([`Astral.sides`](../../Astral/Approach/MQSST.lean#L49)); a tree draws its bipartitions from `X` when every side is in `X*`, trivial splits
  included ([`Astral.DrawsFrom`](../../Astral/Approach/MQSST.lean#L53)). The default mode takes all the bipartitions of the gene trees,
  trivial ones included ([`Astral.defaultBipartitions`](../../Astral/Approach/MQSST.lean#L73)), the exact version all bipartitions
  ([`Astral.allBipartitions`](../../Astral/Approach/MQSST.lean#L77)).
- The recursion is that of lean4-phylogenetics ([`Phylogenetics.astralValue`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L922)), with values in
  `WithBot ℝ`: `⊥` for a set with no binary tree with clusters in `X*`. Its term at `A = S` is
  `W(A'|S - A'|∅)`, which is 0 by the definition of `W` ([`Astral.astralValue_univ`](../../Astral/Approach/Recursion.lean#L710)), the
  supplement's convention for the root. Backtracking is any rule for breaking ties
  ([`Phylogenetics.IsTraceback`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L955)): a tree that ASTRAL can return ([`Astral.IsAstralOutput`](../../Astral/Approach/MQSST.lean#L83)) is the
  unrooted tree of one of them. "ASTRAL returns `T`" ([`Astral.Returns`](../../Astral/Approach/MQSST.lean#L89)) means that it returns a tree
  and that every tree it can return is `T`.
- A rooted tree `T_A` of the supplement on part of the species is a binary rooted tree on `A`
  ([`Phylogenetics.IsBinaryClusterTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L550)). Its nodes are its clusters, with the tripartition formed by
  their two children and the rest of the species. The non-root nodes of a binary rooted tree on all
  the species are the nodes of its unrooted tree, with the same tripartitions
  ([`Astral.card_filter_isAnchorOf_erase`](../../Astral/Approach/Recursion.lean#L343)), which carries Lemma 1 to the rooted trees of the dynamic
  program.
- Running times are counts of the operations that the supplement charges, read from what each of
  its three steps enumerates ([`Astral.astralOperations`](../../Astral/Approach/RunningTime.lean#L66)), with no machine model. Each allowed
  tripartition is counted as two ordered pairs, and the step at `A = S` is counted; the bounds hold
  with explicit constants (`18 n² k x²`, `72 n⁴ k³`) for `k ≥ 1` gene trees, all binary.
- The multispecies coalescent is that of lean4-phylogenetics, on a rooted species tree with
  positive branch lengths, one lineage per species. Independent gene trees are a sequence of random
  rooted gene trees, mutually independent, each with that law ([`Astral.IsMSCSample`](../../Astral/Approach/Coalescent.lean#L47)); such sequences
  exist ([`Astral.exists_isMSCSample`](../../Astral/Approach/Coalescent.lean#L60)). ASTRAL's input is the unrooted topologies of the first `k`
  ([`Astral.geneTrees`](../../Astral/Approach/Coalescent.lean#L93)). "Statistically consistent" is read as: the probability that ASTRAL returns
  the unrooted species tree tends to one as `k` grows ([`Astral.theorem2_exact`](../../Astral/Approach/Theorem2.lean#L332),
  [`Astral.theorem2_default`](../../Astral/Approach/Theorem2.lean#L356)). The intermediate claims are proved in their almost sure form: almost
  surely, for all large `k`.
- The median tree problem (Section 2) is read over binary trees (E8), with the distance from a tree to
  a gene tree the number of quartet trees of the gene tree that the tree violates
  ([`Astral.medianDistance`](../../Astral/Approach/Median.lean#L38)).
- The NP-hardness of MQSST is that of its decision version with all bipartitions ([`Astral.mqsst`](../../Astral/Approach/NPHard.lean#L54)).
  An instance is data: the number `s` of species `0, …, s - 1`, the gene trees, each the list of the
  sides of its splits, each side the list of its species, and a threshold, encoded in binary
  ([`Astral.encMQSST`](../../Astral/Approach/NPHard.lean#L38)). It belongs to the problem when the gene trees are unrooted trees on the species
  and some binary tree on them has score at least the threshold. Polynomial time, NP and
  NP-hardness are those of the CSLib frontier library: multi-tape Turing machines with a binary
  alphabet and finitely many states, verifiers with certificates of polynomial length, and
  polynomial-time many-one reductions from every problem of NP, with any encoding.
- The Challenge restates the definitions in Mathlib's vocabulary ([`Astral/Defs.lean`](../../Astral/Defs.lean), copied into the
  Challenge), and [`Astral/Bridge.lean`](../../Astral/Bridge.lean) proves that each agrees with the library's.

## 7. Departures from the paper's proofs

Every formal proof follows the paper's argument. Where the paper gives no argument for a step ("it
is easy to show"), the formal proof supplies one along the paper's lines:

- Lemma 1: that the paths from `x₁` and `x₂` to `y₂` join at the node `u` where they join on the way
  to `y₁` is proved from the side of the tree that separates the two cherries; `u ≠ v` because `v`
  separates `y₁` from `y₂` and `u` does not.
- `m(q, T_A)` is "either 1 or 2": at most 2 by Lemma 1 on a binary tree on all the species that
  contains `T_A` ([`Astral.exists_binary_extension`](../../Astral/Approach/Recursion.lean#L103)), at least 1 at the least cluster of `T_A` that
  holds two leaves of `q`.
- Theorem 2, default mode: the species tree's topology has positive probability as a gene tree, so
  some gene tree has it with high probability.
- The total support at a split ("Note that this total support is obtained by `C(A') + C(A - A') +
  W(...)`"): the weight of a tree is the sum of the weights of the tripartitions of its nodes, and
  the root's are those of the two children's trees plus its own ([`Astral.total_support`](../../Astral/Approach/Recursion.lean#L637)).
- The formula for `QI` ("note that") and the weight formula: proved by counting, at the one node of
  each gene tree where a quartet tree has its cherry split across two parts of `N`, by Lemma 1
  ([`Astral.qi_eq_card`](../../Astral/Approach/Weights.lean#L600), [`Astral.supp_W`](../../Astral/Approach/Weights.lean#L749)).

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) records two differences from the routes of the paper's
proofs, in [`docs/Astral/route_differences.tsv`](route_differences.tsv):

| Result | The paper | The formalization | Why |
| --- | --- | --- | --- |
| Supplement, "the best MQSST score is half of `C(S)`" | Uses that `C(S)` is, by definition, the largest total support of a rooted tree on `S` | Uses [`Astral.astralValue_eq_sup_nodeCount`](../../Astral/Approach/Recursion.lean#L655) (`C-meaning`), which proves it | `C` is the recursion in the formalization, the maximum in the supplement |
| Proof of Theorem 2, the quartet trees of the species tree are the most probable | Applies Degnan 2013 to each set of four species | Uses the marginalization of the coalescent ([`External.Allman2011.lemma5`](../../Astral/External/Allman2011/Lemma5.lean#L27)) | The paper leaves it implicit |

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| MQSST over all trees | [`Astral.mqsst_not_optimal_of_nonbinary`](../../Astral/Approach/Nonbinary.lean#L106) | – |
| NP-hard | [`Astral.mqsst_npHard`](../../Astral/Approach/NPHard.lean#L375) | [`External.LafondScornavacca2019.reduction`](../../Astral/External/LafondScornavacca2019/Reduction.lean#L200), [`External.LafondScornavacca2019.computableInPolyTime_toInstance`](../../Astral/External/LafondScornavacca2019/PolyTime.lean#L245), [`External.GalilMegiddo1977.cyclicOrdering_npComplete`](../../Astral/External/GalilMegiddo1977/NPComplete.lean#L22) |
| Two nodes | [`Astral.two_nodes`](../../Astral/Approach/Tripartitions.lean#L588) | – |
| Node count | [`Astral.node_count`](../../Astral/Approach/Tripartitions.lean#L456) | – |
| Supp. Lemma 1 | [`Astral.lemma1`](../../Astral/Approach/Tripartitions.lean#L167) | – |
| Supp. mapped | [`Astral.isMappedByLeafSet_iff_nonempty`](../../Astral/Approach/Tripartitions.lean#L482) | – |
| Supp. mapped, nodes | [`Astral.isMappedByLeafSet_iff`](../../Astral/Approach/Tripartitions.lean#L545) | – |
| Supp. mapped, counterex. | [`Astral.isMappedByLeafSet_not_isAnchoredAt`](../../Astral/Approach/Tripartitions.lean#L652) | – |
| C-meaning | [`Astral.nodeCount_spec`](../../Astral/Approach/Recursion.lean#L507) | – |
| C-meaning, value | [`Astral.astralValue_eq_sup_nodeCount`](../../Astral/Approach/Recursion.lean#L655) | – |
| Supp. total support | [`Astral.total_support`](../../Astral/Approach/Recursion.lean#L637) | – |
| Supp. root | [`Astral.astralValue_univ`](../../Astral/Approach/Recursion.lean#L710) | – |
| Final score | [`Astral.final_score`](../../Astral/Approach/Recursion.lean#L730) | – |
| Supp. half | [`Astral.mqsst_score_eq_half`](../../Astral/Approach/Recursion.lean#L788) | – |
| Supp. QI | [`Astral.qi_eq_card`](../../Astral/Approach/Weights.lean#L600) | – |
| Supp. QI, counterex. | [`Astral.qi_ne_card_anchoredAt_both`](../../Astral/Approach/Weights.lean#L638) | – |
| Supp. W | [`Astral.supp_W`](../../Astral/Approach/Weights.lean#L749) | – |
| Thm 1 | [`Astral.theorem1`](../../Astral/Approach/Theorem1.lean#L38) | – |
| Exact version | [`Astral.exact_version`](../../Astral/Approach/Theorem1.lean#L137) | – |
| Supp. Thm 1 | [`Astral.supp_theorem1`](../../Astral/Approach/RunningTime.lean#L158) | – |
| Supp. Cor 1 | [`Astral.supp_corollary1`](../../Astral/Approach/RunningTime.lean#L252) | – |
| Thm 1, time | [`Astral.theorem1_time`](../../Astral/Approach/RunningTime.lean#L277) | – |
| Thm 1, default | [`Astral.theorem1_default`](../../Astral/Approach/RunningTime.lean#L285) | – |
| Thm 2, quartets | [`Astral.quartet_prob_lt`](../../Astral/Approach/Coalescent.lean#L288) | [`External.Degnan2013.unrootedDist_lt_matching`](../../Astral/External/Degnan2013/FourTaxa.lean#L117), [`External.Allman2011.lemma5`](../../Astral/External/Allman2011/Lemma5.lean#L27) |
| Thm 2, unique max | [`Astral.unique_max`](../../Astral/Approach/Theorem2.lean#L297) | [`External.Degnan2013.unrootedDist_lt_matching`](../../Astral/External/Degnan2013/FourTaxa.lean#L117), [`External.Allman2011.lemma5`](../../Astral/External/Allman2011/Lemma5.lean#L27) |
| Thm 2, gene tree | [`Astral.gene_tree_eq`](../../Astral/Approach/Theorem2.lean#L316) | – |
| Thm 2, exact | [`Astral.theorem2_exact`](../../Astral/Approach/Theorem2.lean#L332) | [`External.Degnan2013.unrootedDist_lt_matching`](../../Astral/External/Degnan2013/FourTaxa.lean#L117), [`External.Allman2011.lemma5`](../../Astral/External/Allman2011/Lemma5.lean#L27) |
| Thm 2, default | [`Astral.theorem2_default`](../../Astral/Approach/Theorem2.lean#L356) | [`External.Degnan2013.unrootedDist_lt_matching`](../../Astral/External/Degnan2013/FourTaxa.lean#L117), [`External.Allman2011.lemma5`](../../Astral/External/Allman2011/Lemma5.lean#L27) |
| Thm 2, note | [`Astral.thm2_note`](../../Astral/Approach/Theorem2.lean#L397) | – |
| Median | [`Astral.median_iff`](../../Astral/Approach/Median.lean#L55) | – |
| Median, consistent | [`Astral.median_consistent`](../../Astral/Approach/Median.lean#L103) | [`External.Degnan2013.unrootedDist_lt_matching`](../../Astral/External/Degnan2013/FourTaxa.lean#L117), [`External.Allman2011.lemma5`](../../Astral/External/Allman2011/Lemma5.lean#L27) |

Every proof uses the results that the paper's proof cites ([`docs/Astral/paper_routes.tsv`](paper_routes.tsv), written
from the text, since the paper has no TeX source), except the differences recorded in
[`docs/Astral/route_differences.tsv`](route_differences.tsv), each with its reason (Section 7).

## 9. Not formalized

- The experiments and their discussion (Sections 3 and 4, and the supplement's Sections 2 and 3), the
  heuristics for enlarging `X`, and the supplement's remark after Corollary 1 that the running time
  "is better expressed as a function of the number of distinct tripartitions", which states no
  bound.

## 10. The paper in the literature

The search was made on 2026-12-05, on the web (publishers' pages, Crossref, Europe PMC, arXiv and
bioRxiv, citation listings), starting from the paper's own account of earlier work. Each work below
is described from its abstract or, where marked, from its text; works known only from a listing are
marked as such. Crossref lists no erratum or correction of the paper, and none was found.

### Before the paper

- Quartet problems. Steel (J. Classification 9 (1992) 91-116,
  [doi:10.1007/BF02618470](https://doi.org/10.1007/BF02618470)) proves that deciding whether a set of
  quartet trees is compatible with one tree is NP-complete. Jiang, Kearney and Li (SIAM J. Comput. 30
  (2001) 1942-1961, [doi:10.1137/S0097539799361683](https://doi.org/10.1137/S0097539799361683); FOCS
  1998; text read) prove Maximum Quartet Consistency NP-complete for complete sets of quartet
  topologies, give a polynomial-time approximation scheme for it and a method of quartet cleaning,
  and apply the scheme to the quartet consensus problem for a constant number of trees; the paper
  cites them for the NP-hardness of its problem (E1).
- Bryant and Steel, "Constructing optimal trees from quartets" (J. Algorithms 38 (2001) 237-259,
  [doi:10.1006/jagm.2000.1133](https://doi.org/10.1006/jagm.2000.1133); SODA 1999; text read). They solve Split Constrained Quartet
  Optimization: given weights on quartet trees, a set of splits and a bound `d` on the degrees, find a
  tree whose splits are in the set, with degrees at most `d`, of largest total weight. Their Theorem
  2.2 gives a dynamic program over the clusters of the splits, in `O(n⁴k + n²dk^{d-1})` time for `k`
  splits; without the degree bound the problem is NP-complete, even with nonnegative weights (their
  Theorem 3.3). Their Section 1.3.3 proposes the use that ASTRAL makes of it: the splits that appear in
  at least one input tree, and each quartet tree weighted by the number of input trees that display
  it. For binary trees (`d = 3`) this is the problem of Theorem 1 and an algorithm for it, with a
  proof, years before the paper, which does not cite it. Lafond and Scornavacca (below) describe
  ASTRAL as an implementation of Bryant and Steel's work. The paper's own contributions remain the
  weights of tripartitions computed from the gene trees without listing quartet trees, its
  running-time analysis in terms of `X`, and Theorem 2.
- Bansal, Dong and Fernández-Baca, "Comparing and aggregating partially resolved trees" (Theor.
  Comput. Sci. 412 (2011) 6634-6652, [doi:10.1016/j.tcs.2011.08.027](https://doi.org/10.1016/j.tcs.2011.08.027);
  arXiv 0906.5089; LATIN 2008). They pose the median tree problem for the quartet distance, ASTRAL's
  problem with all bipartitions, conjecture that it is NP-hard, and prove that the best input tree is
  a 2-approximation. For trees that need not be binary they charge a cost `p` for unresolved quartet
  trees: for `p ≥ 2/3` some median tree is binary, and for `p ∈ [1/2, 2/3)` the median of binary trees
  can be unresolved. The paper does not cite them.
- Dynamic programs over clusters for species trees: the paper calls its dynamic program similar to
  that of Hallett and Lagergren (RECOMB 2000,
  [doi:10.1145/332306.332359](https://doi.org/10.1145/332306.332359)) for duplication and loss, and to
  that of Yu, Warnow and Nakhleh (RECOMB 2011; J. Comput. Biol. 18 (2011) 1543-1559,
  [doi:10.1089/cmb.2011.0174](https://doi.org/10.1089/cmb.2011.0174)) for minimizing deep coalescence
  over the clusters of the gene trees, which extends that of Than and Nakhleh (PLoS Comput. Biol. 5
  (2009) e1000501, [doi:10.1371/journal.pcbi.1000501](https://doi.org/10.1371/journal.pcbi.1000501)).
- Consistency under the multispecies coalescent. Allman, Degnan and Rhodes (J. Math. Biol. 62 (2011)
  833-862, [doi:10.1007/s00285-010-0355-7](https://doi.org/10.1007/s00285-010-0355-7); text read) prove
  that the distribution of unrooted gene trees identifies the unrooted species tree on four taxa and
  the rooted one on five or more; their Section 4.1 gives the four-taxon probabilities,
  `1 - (2/3)e^{-t}` for the matching quartet tree and `(1/3)e^{-t}` for each other, and states that
  the most probable unrooted gene tree has the topology of the species tree, the fact that Theorem 2
  needs (Section 2). Degnan (Syst. Biol. 62 (2013) 574-590,
  [doi:10.1093/sysbio/syt023](https://doi.org/10.1093/sysbio/syt023); text read) shows that
  anomalous unrooted gene trees exist for every species tree topology on seven taxa or more, and
  characterizes them on five and six; his introduction states the four-taxon fact, for which the
  paper cites him, and derives it from the most probable rooted gene tree. Degnan, DeGiorgio,
  Bryant and Rosenberg (Syst. Biol. 58 (2009) 35-54) prove that the R* consensus, built from the most
  frequent rooted triple on each set of three taxa, is consistent: a consensus of gene trees built
  from dominant triples, where ASTRAL maximizes the total agreement.
- Consistent summary methods before ASTRAL, each with a claim of consistency (abstracts read): STAR
  and STEAC (Liu, Yu, Pearl, Edwards 2009) and MP-EST (Liu, Yu, Edwards 2010), on rooted gene trees,
  MP-EST with a heuristic search; GLASS (Mossel, Roch 2010), from coalescence times; NJst (Liu, Yu
  2011), from unrooted gene trees by distances; the population tree of BUCKy (Larget et al. 2010),
  from quartet concordance factors. None maximizes the quartet score exactly.

### Concurrent work

- SVDquartets (Chifman, Kubatko, Bioinformatics 30 (2014) 3317-3324,
  [doi:10.1093/bioinformatics/btu530](https://doi.org/10.1093/bioinformatics/btu530), online
  2014-08-07, two weeks before the paper) infers each quartet from site patterns by algebraic
  statistics, not from gene trees, and assembles the quartets with Quartet MaxCut.
- Weighted Quartet MaxCut (Avni, Cohen, Snir, Syst. Biol. 64 (2015) 233-242, online 2014-11-19)
  assembles weighted quartets heuristically.

Neither builds on the paper, nor the paper on them; neither solves MQSST exactly.

### Since the paper

- Running time. ASTRAL-II (Mirarab, Warnow, Bioinformatics 31 (2015) i44-i52,
  [doi:10.1093/bioinformatics/btv234](https://doi.org/10.1093/bioinformatics/btv234); text read)
  proves `O(nk|X|²)` for binary gene trees (its Theorem 2), scoring each tripartition in `O(nk)`, and
  states default-mode consistency for any `X` containing the bipartitions of the gene trees (its
  Theorem 1). Kane and Tao (Electron. J. Combin. 24 (2017) P2.31,
  [doi:10.37236/6797](https://doi.org/10.37236/6797)) bound by `|X|^{3/log₃(27/4)}`, about
  `|X|^{1.726}`, the number of triples `(A₁, A₂, A)` of `X` with `A` the disjoint union of `A₁` and
  `A₂`, a sharp exponent, motivated by ASTRAL. ASTRAL-III (Zhang, Rabiee, Sayyari, Mirarab, BMC
  Bioinformatics 19 (2018) 153, [doi:10.1186/s12859-018-2129-y](https://doi.org/10.1186/s12859-018-2129-y);
  text read) derives `O(nk|X|^{1.726})` for ASTRAL-II (its Corollary 1) and runs in
  `O(D (nk)^{1.726})`, with `D = O(nk)`, by keeping `|X| = O(nk)` (its Theorem 1). No later work says
  that the paper's analysis is wrong.
- Complexity and approximation. Lafond and Scornavacca (arXiv
  [1610.00505](https://arxiv.org/abs/1610.00505), 2016; CPM 2017; Theor. Comput. Sci. 769 (2019) 1-17,
  [doi:10.1016/j.tcs.2018.10.005](https://doi.org/10.1016/j.tcs.2018.10.005); text read) prove Weighted
  Quartet Consensus NP-hard (E1), answering the question of Bansal, Dong and Fernández-Baca and of
  Mirarab's thesis. In the journal version they give a polynomial-time approximation scheme, from
  Jiang, Kearney and Li's, which they call impractical, and a practical 1/2-approximation; they show,
  from Bansal, Dong and Fernández-Baca's bound for the best input tree, that ASTRAL's output is a
  2-approximation for the minimization version, Weighted Minimum Quartet Inconsistency, and that
  ASTRAL cannot be an approximation scheme: on one of their instances it attains 176 of the optimal
  180 quartet trees. They conjecture that ASTRAL does better than factor 2 for the minimization
  version.
- Drafts in the collection's catalogue of open questions,
  [phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions), unrefereed,
  claim answers to questions posed near the paper: to Lafond and Scornavacca's question on ASTRAL's
  ratio (`lafond2019.2`), that ASTRAL restricted to the bipartitions of `k` input trees has worst
  ratio exactly `2 - 2/k` for Weighted Minimum Quartet Inconsistency, with a family of instances
  approaching it, so that no ratio below 2 holds for all `k`; to their question on the variant with
  non-binary output (`lafond2019.3`), that every positive penalty for unresolved quartet trees makes
  it NP-complete.
- Sample complexity. Shekhar, Roch and Mirarab (IEEE/ACM TCBB 15 (2018) 1738-1747,
  [doi:10.1109/TCBB.2017.2757930](https://doi.org/10.1109/TCBB.2017.2757930); arXiv 1704.06831) prove
  that the exact version of ASTRAL recovers the species tree with high probability from
  `O(f^{-2} log n)` true gene trees, where `f` is the length of the shortest branch, and a matching
  lower bound `Ω(f^{-2} log n)`. For the default mode they point to the number of gene trees needed
  before every bipartition of the species tree appears in one, bounded by Uricchio, Warnow and
  Rosenberg (BMC Bioinformatics 17 (2016) 417, [doi:10.1186/s12859-016-1266-4](https://doi.org/10.1186/s12859-016-1266-4)),
  and leave tighter bounds to future work (`shekhar2018.2` in the catalogue of open questions); a
  draft there claims a worst-case number of order `2^n √n log(n/δ)` when the branches may be
  arbitrarily short, and of order `log(n/δ)` for a fixed shortest branch. Chan, Li and Scornavacca
  (J. Math. Biol. 85 (2022) 22) prove that the error probability of quartet-maximizing methods
  decays exponentially in the number of gene trees.
- The limits of Theorem 2. Outside its hypotheses consistency fails: with gene flow (Solís-Lemus,
  Yang, Ané, Syst. Biol. 65 (2016) 843-851; abstract read); with a bounded sequence length per locus
  (Roch, Nute, Warnow, Syst. Biol. 68 (2019) 281-297,
  [doi:10.1093/sysbio/syy061](https://doi.org/10.1093/sysbio/syy061)); and under some models of missing
  data, for the default mode of this paper (Nute, Chou, Molloy, Warnow, BMC Genomics 19 (2018) 286,
  Theorem 7(2), under their model `M_fsc` with more species than gene trees; its Theorem 7(1) proves
  consistency under independent deletion of taxa, and its correction, BMC Genomics 21 (2020) 133,
  concerns another theorem, on NJst and ASTRID).
- Other models. ASTRAL on several individuals per species (ASTRAL-multi, Rabiee, Sayyari, Mirarab,
  Mol. Phylogenet. Evol. 130 (2019) 286-296); the consistency of ASTRAL on single-copy and
  multi-copy gene trees under gene duplication and loss (Legried, Molloy, Warnow, Roch, J. Comput.
  Biol. 28 (2021) 452-468, exact and default mode) and under duplication, loss and coalescence
  together (Markin, Eulenstein, Bioinformatics 37 (2021) 4064-4074); ASTRAL-Pro (Zhang, Scornavacca,
  Molloy, Mirarab, Mol. Biol. Evol. 37 (2020) 3292-3307), consistent under duplication and loss given
  correctly tagged and rooted gene trees, with consistency under duplication, loss and coalescence
  left open there; a 2026 preprint of Parsons, Liu, Dua, Markin and Molloy (bioRxiv) claims a
  definition of correct tagging for that setting, with no consistency proof.
- Weighted ASTRAL (Zhang, Mirarab, Mol. Biol. Evol. 39 (2022) msac215) weights quartet trees by
  branch support and length; with support weighting it proves consistency on a larger set of
  parameters of a model with gene tree error, and with length weighting only a comparison of error
  probabilities. ASTER (Zhang, Nielsen, Mirarab, Mol. Biol. Evol. 42 (2025) msaf172) introduces
  ASTRAL-IV and ASTRAL-Pro 3, which search heuristically (placement and nearest-neighbor
  interchanges) before an ASTRAL-like dynamic program, with no exactness theorem.

### Formalizations

- lean4-phylogenetics, the root of the collection that this repository belongs to, defines ASTRAL's
  recursion and backtracking ([`Phylogenetics.astralValue`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L922), [`Phylogenetics.IsTraceback`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L955)) and proves
  the optimality part of Theorem 1 by an argument on rooted trees; this formalization uses its
  definitions and proves Theorem 1 by the paper's argument. lean4-allman2011 formalizes Allman,
  Degnan and Rhodes 2011, and this formalization uses it for the cited results.
- Two other repositories of the collection formalize papers that use ASTRAL: lean4-tob-qmc (Dai, Han,
  Molloy 2026) and lean4-camus (Willson, Warnow 2026). They were not consulted.
- Outside the collection, the search found a formalization of phylogenetic trees in Isabelle/HOL
  (Filali 2007, listing only) and a preprint on quartet weights with Lean files (Waddell, arXiv
  2609.00614, 2026), neither on ASTRAL, quartet consensus or the multispecies coalescent.

## 11. What's next

### Open directions

- Approximating the quartet median. Weighted Quartet Consensus has an approximation scheme, an
  impractical one; Lafond and Scornavacca ask how well its minimization version, Weighted Minimum
  Quartet Inconsistency, can be approximated. ASTRAL in default mode does not do better than `2 - 2/k` in
  the worst case (Section 10), so a ratio below 2 for all `k` needs another algorithm than the best
  tree with the bipartitions of the input trees: for example one that adds bipartitions absent from
  all inputs, as the median tree may need.
- The default mode with fewer gene trees. Theorem 2's argument for the default mode waits for a gene
  tree equal to the species tree, whose probability decreases quickly with the number of species;
  the paper's own remark, [`Astral.thm2_note`](../../Astral/Approach/Theorem2.lean#L397), is that it suffices that each bipartition of the species
  tree appears in some gene tree, as later proofs use (Nute et al. 2018, Legried et al. 2021). How
  many gene trees this needs, jointly in the number of species and the shortest branch, is the open
  part of Shekhar, Roch and Mirarab's question (Section 10).

### Simpler proofs

- Lemma 1, the third side. The supplement's step that the paths from `x₁` and `x₂` to `y₂` join at
  the same node `u` follows from the side of the tree that separates the two cherries: it holds
  `x₁, x₂`, which `u` separates, so its complement, with `y₁, y₂`, lies in one side of `u`. The
  argument does not need the tree to be binary. Checked in Lean ([`Astral.lemma1`](../../Astral/Approach/Tripartitions.lean#L167)).
- The two nodes of a quartet tree, on rooted trees. On a binary rooted tree, the two nodes are found
  without the unrooted tree: for each cherry, the least cluster containing it if it avoids the other
  cherry, and otherwise the parent of the largest cluster containing the other cherry and avoiding
  it. This proves the final score directly on the rooted trees of the dynamic program, without the
  correspondence between their nodes and those of the unrooted tree. Checked in Lean
  ([`Phylogenetics.IsHierarchy.card_filter_isAnchorOf`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L427) in lean4-phylogenetics, and the bound
  [`Astral.card_filter_isAnchorOf_le`](../../Astral/Approach/Recursion.lean#L423) for any rooted tree); the formalization follows the paper's
  route through Lemma 1.
- Lafond and Scornavacca's Theorem 1 without their Lemma 3. The converse of the reduction takes an
  optimal tree, shows by Lemma 3 (over a page of their Section 3, removing leaves of `W` and `Z` and grafting the trees back) that it
  is a `(W, Z)`-augmented caterpillar, and orders the elements along it. Any tree `M` will do: for
  leaves `w` of `W` and `z` of `Z`, the relation "`M` displays `wx|yz`" is a strict partial order on
  the elements, since two sides of `M` that hold `w` and avoid `z` are nested. If no ordering
  satisfies the triples, a linear extension of it and their Lemma 1 give a triple with at most one
  of its pairs in the order, which bounds the in-quartets as in their proof; the quartet trees with
  two leaves of `W` or of `Z` that `M` shares with a gene tree are at most those of the gene tree.
  This is the formalization's proof ([`External.LafondScornavacca2019.reduction`](../../Astral/External/LafondScornavacca2019/Reduction.lean#L200)), and it bounds the
  score of every tree, not only of the optimal ones.

### The formalization

- MQSST in NP. The paper does not claim it, and it is not formalized: a verifier would check that
  the gene trees are unrooted trees on the species, which takes polynomial time but is not proved
  so in Lean, and compute the score of a binary tree given as the certificate.
- The NP-hardness of MQSST is not among the Challenge's theorems: its definitions of polynomial
  time and NP are those of the CSLib frontier library, which a Challenge may not import. They can be
  restated in the vocabulary of Mathlib and CSLib, as the package lean4-complexity does for its
  Palomar entry.
- [`Astral/Basic/`](../../Astral/Basic) holds two lemmas on finite sets and binomial coefficients, candidates for Mathlib.
- The tripartitions of a binary tree, Lemma 1, the count `F(a, b, c)`, `QI`, the weight formula and
  the correspondence between the nodes of rooted and unrooted trees serve every paper of the ASTRAL
  family (ASTRAL-II, ASTRAL-III, weighted ASTRAL, ASTRAL-Pro); by the conventions of the collection
  they move to the library of the hub lean4-phylo-species-tree when a second paper uses them.
- [`Astral/External/`](../../Astral/External) states Degnan's four-taxon result and the marginalization of Allman, Degnan and
  Rhodes; both are reusable by any formalization of a quartet-based method under the coalescent.
- The running times are counts of operations; a cost model in which the recursion is evaluated would
  connect them to the computation, and ASTRAL-II's `O(nk|X|²)` would follow from the same counts with
  the cost of a tripartition's weight lowered to `O(nk)`.
