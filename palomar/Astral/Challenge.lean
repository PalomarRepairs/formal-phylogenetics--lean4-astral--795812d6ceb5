module

public import Mathlib

/-!
# Challenge: ASTRAL (Mirarab et al. 2014)

The main results of S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson and T. Warnow,
*ASTRAL: genome-scale coalescent-based species tree estimation*, Bioinformatics 30(17) (2014)
i541–i548, doi:10.1093/bioinformatics/btu462, with its Supplementary Material, stated in the
vocabulary of Mathlib. The definitions below and the theorems are in the namespace
`AstralChallenge`.

## The objects (the shared definitions below)

* Species form a finite type `X`. A rooted tree is the set of its clusters; a *hierarchy* contains
  `X` and every singleton, has nonempty clusters, and any two of them are nested or disjoint. An
  unrooted tree is the set of the sides of its splits, trivial splits included (`unroot G` for a
  rooted tree `G`); `IsBinaryTree T` says that `T` has a rooting in which every cluster with at
  least two species has exactly two children.
* A quartet tree `ab|cd` is the pair of its cherries `{{a, b}, {c, d}}`; `Displays T s` says that a
  side of `T` meets `{a, b, c, d}` in a cherry of `s`.
* MQSST (Section 2): the input is a list `𝒯 : Fin k → Finset (Finset X)` of unrooted gene trees and
  a set `𝒳` of bipartitions `{A, Aᶜ}` (`IsBipartition`); `geneWeight 𝒯 q` is the number of gene
  trees displaying `q`, and `score 𝒯 T` the sum of `geneWeight 𝒯 q` over the quartet trees `q`
  displayed by `T`. `IsMQSSTOptimal 𝒯 𝒳 T`: `T` is a binary tree drawing its bipartitions from `𝒳`
  (`DrawsFrom`) with the largest score among such trees. The default mode takes
  `defaultBipartitions 𝒯`, the bipartitions of the gene trees; the exact version
  `allBipartitions`.
* ASTRAL: `sides 𝒳` is the set `X*` of the sides of the bipartitions; `astralValue` is the
  recursion `C(A) = max (C(A') + C(A - A') + W(A'|A - A'|S - A))` over `A', A - A' ∈ X*`, with
  `C({x}) = 0`, where `W(A|B|C)` (`tripartitionWeight`) is the total weight of the quartet trees
  with one cherry split between two of the parts and the other inside the third (`IsAnchoredAt`).
  `IsTraceback` is backtracking under any rule for breaking ties; `IsAstralOutput 𝒯 𝒳 T` says that
  `T` is the unrooted tree of a tree backtracking produces from `S`, and `Returns 𝒯 𝒳 T` that ASTRAL
  produces a tree and every tree it can produce is `T`.
* Running times are counts of the operations of the supplement's three steps, with its unit costs
  (`astralOperations`): `n` for each pair of a cluster of `X* ∪ {S}` and a cluster of `X*`; `n` for
  each pair of an allowed tripartition (`allowedTripartitions`) and a node of a gene tree (a node of
  degree at least three is the partition of the species it induces, `IsVertexPartition`); one for
  each pair `A' ⊂ A` in the recursion.
* The multispecies coalescent: a `SpeciesTree X` is a hierarchy with a positive length, in
  coalescent units, on each edge below the root; `rootedDist σ id G` is the probability of the
  rooted gene tree `G` with one lineage per species, defined through Kingman's coalescent on forests
  (the matrix exponential `exp (t • Q)` of its generator, and its limit above the root).
  `IsMSCSample σ P G`: the random rooted gene trees `G 0, G 1, …` are independent with that law;
  `geneTrees G k ω` lists the unrooted topologies of the first `k`.

## The theorems

* `theorem1` (Theorem 1): if some binary tree draws its bipartitions from `𝒳`, ASTRAL returns a
  tree, and every tree it can return is an optimal solution of MQSST.
* `theorem1_time` (Theorem 1): for `k ≥ 1` binary gene trees and `x` bipartitions, ASTRAL takes at
  most `18 n² x² k` operations: `O(n²x²k)`.
* `theorem1_default` (Theorem 1): in default mode, `x ≤ 2nk` and ASTRAL takes at most
  `72 n⁴ k³` operations: `x = O(nk)` and `O(n⁴k³)`.
* `theorem2_exact`, `theorem2_default` (Theorem 2): for a binary species tree, the probability that
  ASTRAL, run exactly or in default mode on `k` gene trees, returns the unrooted species tree
  tends to `1` as `k → ∞`.

Compared theorems, which tie the definitions to known facts:

* `rootedDist_three`: for the species tree `((a,b):t,c)`, the matching rooted gene tree has
  probability `1 - (2/3) e^{-t}`.
* `returns_of_forall_eq`: if all the gene trees, at least one, are the same binary tree `T`, ASTRAL
  in default mode returns `T`.
* `exists_isMSCSample`: every species tree has a sample of independent gene trees from the
  multispecies coalescent on it, so that Theorem 2 is not vacuous.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace AstralChallenge

open Finset MeasureTheory

section Kingman

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The roots of a forest `F`: its maximal clusters. -/
def roots (F : Finset (Finset L)) : Finset (Finset L) :=
  F.filter fun A => ∀ B ∈ F, A ⊆ B → B = A

/-- The generator of Kingman's coalescent on forests. From a forest `F` with `k` roots, each of
the `k.choose 2` pairs of distinct roots `A, B` merges at rate `1`; the merge adds the cluster
`A ∪ B` to `F`. -/
noncomputable def kingmanGenerator : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G =>
    if G = F then -((#(roots F)).choose 2 : ℝ)
    else if ∃ A ∈ roots F, ∃ B ∈ roots F, A ≠ B ∧ G = insert (A ∪ B) F then 1 else 0

/-- The transition probabilities of Kingman's coalescent on forests over a time `t`, in
coalescent units: the matrix exponential `exp (t • Q)` of the generator. -/
noncomputable def kingmanTransition (t : ℝ) : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  NormedSpace.exp (t • kingmanGenerator)

/-- The transition probabilities of Kingman's coalescent on forests over an infinite time: the
entrywise limits of `kingmanTransition t` as `t → ∞`. -/
noncomputable def kingmanAbsorption : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G => Filter.limUnder Filter.atTop fun t : ℝ => kingmanTransition t F G

end Kingman

section MultispeciesCoalescent

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- A hierarchy of clusters on `X`: a rooted tree on `X` given by its clusters. It contains `X` and
every singleton, its clusters are nonempty, and any two of them are nested or disjoint. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The children of a cluster `A` in a family `H` of clusters: the maximal members of `H`
strictly contained in `A`. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The forest of singleton clusters `{l}` of the lineages `l` sampled from the taxa in `A` (at an
internal cluster these singletons already belong to the forests of its children). -/
def sampledForest (s : L → X) (A : Finset X) : Finset (Finset L) :=
  (univ.filter fun l => s l ∈ A).image fun l => {l}

/-- The population on the edge above the cluster `A`: Kingman's coalescent runs for the time
`len A`, or, above the root `A = univ`, for an infinite time. -/
noncomputable def populationKernel (len : Finset X → ℝ) (A : Finset X) :
    Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  if A = univ then kingmanAbsorption else kingmanTransition (len A)

/-- The multispecies coalescent on the species tree with clusters `H` and edge lengths `len`,
with lineages sampled according to `s : L → X`: `forestDist H len s A G` is the probability that
the forest of gene lineages leaving the population above the cluster `A` (at its ancient end) is
`G`. The forests leaving the populations of the children of `A` are independent; their union,
together with the singletons of the lineages sampled at `A`, enters the population above `A`. -/
noncomputable def forestDist (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X)
    (A : Finset X) (G : Finset (Finset L)) : ℝ :=
  ∑ f : childClusters H A → Finset (Finset L),
    (∏ B : childClusters H A, forestDist H len s B (f B)) *
      populationKernel len A (univ.sup f ∪ sampledForest s A) G
termination_by #A
decreasing_by exact card_lt_card (mem_filter.1 B.2).2.1

/-- A rooted species tree on the taxa `X`: a hierarchy of clusters on `X`, with a strictly positive
length, in coalescent units, on the edge above each cluster other than the root `univ`. The
lengths of pendant edges (above singletons) matter only when several lineages are sampled from a
taxon. -/
structure SpeciesTree (X : Type*) [Fintype X] [DecidableEq X] where
  /-- The clusters: the sets of taxa below the nodes of the tree. -/
  clusters : Finset (Finset X)
  univ_mem : (univ : Finset X) ∈ clusters
  singleton_mem : ∀ x : X, {x} ∈ clusters
  nonempty_of_mem : ∀ A ∈ clusters, A.Nonempty
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  /-- The length of the edge above each cluster (its value at `univ` and at non-clusters is
  irrelevant). -/
  length : Finset X → ℝ
  length_pos : ∀ A ∈ clusters, A ≠ univ → 0 < length A

/-- The unrooted tree of a rooted tree (or of a rooted forest) `G`: the sides of the splits
induced by its non-root clusters. -/
def unroot (G : Finset (Finset L)) : Finset (Finset L) :=
  G.erase univ ∪ (G.erase univ).image compl

namespace SpeciesTree

/-- A species tree is binary if every cluster with at least two taxa is the union of two disjoint
clusters (equivalently, every internal node has exactly two children). -/
def IsBinary (σ : SpeciesTree X) : Prop :=
  ∀ A ∈ σ.clusters, 2 ≤ #A → ∃ B ∈ σ.clusters, ∃ C ∈ σ.clusters, Disjoint B C ∧ B ∪ C = A

/-- The distribution of rooted gene trees (topologies, given by their clusters) under the
multispecies coalescent on `σ`, with lineages sampled according to `s : L → X`. -/
noncomputable def rootedDist (σ : SpeciesTree X) (s : L → X) (G : Finset (Finset L)) : ℝ :=
  forestDist σ.clusters σ.length s univ G

end SpeciesTree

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

/-- ASTRAL's input after `k` genes: the unrooted topologies of the first `k` gene trees. -/
def geneTrees {Ω : Type*} (G : ℕ → Ω → Finset (Finset X)) (k : ℕ) (ω : Ω) :
    Fin k → Finset (Finset X) :=
  fun i => unroot (G i ω)

end MultispeciesCoalescent

section Trees

open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A binary unrooted tree: it has a binary rooting, in which every cluster with at least two taxa
has exactly two children. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- A resolved quartet tree `ab|cd`: the unordered pair of its cherries `{a,b}`, `{c,d}`. -/
def IsQuartetTree (s : Finset (Finset X)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

/-- The resolved quartet trees on `X`. -/
abbrev QuartetTree (X : Type*) [DecidableEq X] := {s : Finset (Finset X) // IsQuartetTree s}

instance : Fintype (QuartetTree X) := Fintype.ofFinite _

omit [Fintype X] in
/-- The four taxa of a quartet tree. -/
def QuartetTree.taxa (s : QuartetTree X) : Finset X := s.val.sup id

/-- The tree (given by the sides of its splits) displays the quartet tree `ab|cd`: some split
restricts to `ab|cd`. -/
def Displays (T : Finset (Finset X)) (s : QuartetTree X) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val

/-- The Maximum Quartet Support objective, or weighted quartet score of `T`: the sum, over the quartet
trees that `T` displays, of the weight `w`. -/
def quartetSupport (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : ℝ :=
  ∑ s, if Displays T s then w s else 0

/-- The bipartition `(A | S - A)` with side `A`: the unordered pair of its two sides. -/
def bipartition (A : Finset X) : Finset (Finset X) := {A, Aᶜ}

/-- A bipartition of the species: the pair of the two sides of a split, both nonempty. -/
def IsBipartition (b : Finset (Finset X)) : Prop :=
  ∃ A : Finset X, A.Nonempty ∧ Aᶜ.Nonempty ∧ b = bipartition A

/-- `X*`, the sets that are a side of a bipartition of `𝒳`. -/
def sides (𝒳 : Finset (Finset (Finset X))) : Finset (Finset X) := 𝒳.biUnion id

/-- The tree `T` draws its bipartitions from `𝒳`: the bipartition of each edge of `T` is in `𝒳`. -/
def DrawsFrom (T : Finset (Finset X)) (𝒳 : Finset (Finset (Finset X))) : Prop :=
  ∀ A ∈ T, bipartition A ∈ 𝒳

/-- `w(q, 𝒯)`: the number of trees of the list `𝒯` that display the quartet tree `q`. -/
def geneWeight {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (q : QuartetTree X) : ℝ :=
  ((univ.filter fun i => Displays (𝒯 i) q).card : ℝ)

/-- The MQSST objective `∑_{q ∈ Q(T)} w(q, 𝒯)`. -/
def score {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (T : Finset (Finset X)) : ℝ :=
  quartetSupport (geneWeight 𝒯) T

/-- An optimal solution of MQSST: a binary tree drawing its bipartitions from `𝒳` whose score is
the largest among those trees. -/
structure IsMQSSTOptimal {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop where
  isBinaryTree : IsBinaryTree T
  drawsFrom : DrawsFrom T 𝒳
  le : ∀ T', IsBinaryTree T' → DrawsFrom T' 𝒳 → score 𝒯 T' ≤ score 𝒯 T

/-- The default mode: all the bipartitions of the input gene trees. -/
def defaultBipartitions {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) : Finset (Finset (Finset X)) :=
  (univ.biUnion 𝒯).image bipartition

/-- The exact version: all bipartitions of the species. -/
def allBipartitions : Finset (Finset (Finset X)) :=
  (univ.filter fun A : Finset X => A.Nonempty ∧ Aᶜ.Nonempty).image bipartition

/-- `s` is the quartet tree `ab|cd` with `a ∈ A`, `b ∈ B` and `c, d ∈ C`. -/
def IsSplitBy (A B C : Finset X) (s : QuartetTree X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ({a, b} : Finset X) ∈ s.val ∧ s.taxa \ {a, b} ⊆ C

/-- The quartet tree `s` is associated to the tripartition `(A|B|C)`: one cherry has its taxa in two
of the parts, and the other cherry lies in the third part. -/
def IsAnchoredAt (A B C : Finset X) (s : QuartetTree X) : Prop :=
  IsSplitBy A B C s ∨ IsSplitBy B C A s ∨ IsSplitBy C A B s

/-- The weight `W(A|B|C)` of a tripartition: the total weight of the quartet trees associated to
it. -/
def tripartitionWeight (w : QuartetTree X → ℝ) (A B C : Finset X) : ℝ :=
  ∑ s, if IsAnchoredAt A B C s then w s else 0

/-- The allowed splits of `C`: the nonempty `A' ⊂ C` with `A' ∈ X*` and `C - A' ∈ X*`. -/
def astralSplits (𝒞 : Finset (Finset X)) (C : Finset X) : Finset (Finset X) :=
  𝒞.filter fun A => A.Nonempty ∧ A ⊂ C ∧ C \ A ∈ 𝒞

/-- The recursion of ASTRAL: `C(A) = max {C(A') + C(A - A') + W(A'|A - A'|S - A)}`, over the allowed
splits of `A`, with the boundary condition `C({x}) = 0`. The value `⊥` means that `A` has no binary
tree with clusters in `𝒞`. -/
def astralValue (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) : WithBot ℝ :=
  if C.card = 1 then 0 else
    (astralSplits 𝒞 C).attach.sup fun A =>
      astralValue w 𝒞 A.1 + astralValue w 𝒞 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by C.card
decreasing_by
  · exact card_lt_card (mem_filter.1 A.2).2.2.1
  · obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 A.2
    exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- The allowed splits of `C` attaining the maximum in the recursion, among which backtracking
chooses. -/
def optimalSplits (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    Finset (Finset X) :=
  (astralSplits 𝒞 C).filter fun A =>
    astralValue w 𝒞 C = astralValue w 𝒞 A + astralValue w 𝒞 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties: `R` is a tree that backtracking can produce
from `C`. -/
inductive IsTraceback (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) :
    Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsTraceback w 𝒞 {x} {{x}}
  | node {C A : Finset X} {R₁ R₂ : Finset (Finset X)} (hA : A ∈ optimalSplits w 𝒞 C)
      (h₁ : IsTraceback w 𝒞 A R₁) (h₂ : IsTraceback w 𝒞 (C \ A) R₂) :
      IsTraceback w 𝒞 C (insert C (R₁ ∪ R₂))

/-- An output of ASTRAL on the gene trees `𝒯` with the bipartitions `𝒳`: the unrooted tree of a
tree that backtracking produces from the recursion over the allowed clusters `X*`. -/
def IsAstralOutput {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  ∃ R, IsTraceback (geneWeight 𝒯) (sides 𝒳) univ R ∧ T = unroot R

/-- ASTRAL returns `T`: it returns a tree, and every tree it can return is `T`, whatever the rule
for breaking ties. -/
def Returns {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  (∃ T', IsAstralOutput 𝒯 𝒳 T') ∧ ∀ T', IsAstralOutput 𝒯 𝒳 T' → T' = T

/-- A vertex of degree at least three of the tree `T`: the partition of the taxa according to the
components of the tree with the vertex deleted. -/
structure IsVertexPartition (T P : Finset (Finset X)) : Prop where
  mem : ∀ B ∈ P, B ∈ T
  pairwiseDisjoint : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
  cover : P.sup id = univ
  three_le : 3 ≤ P.card
  edge_in_block : ∀ C ∈ T, (∃ B ∈ P, C ⊆ B) ∨ ∃ B ∈ P, Cᶜ ⊆ B

/-- The nodes of degree at least three of the tree `T`, as the partitions of the species that they
induce. -/
def vertices (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  univ.filter fun P => IsVertexPartition T P

/-- The allowed tripartitions, as the pairs `(A, A')` with `A ∈ X*` or `A = S`, `A' ∈ X*`, `A' ⊂ A`
and `A - A' ∈ X*`: the tripartition is `(A'|A - A'|S - A)`. -/
def allowedTripartitions (𝒞 : Finset (Finset X)) : Finset (Finset X × Finset X) :=
  ((insert univ 𝒞) ×ˢ 𝒞).filter fun p => p.2 ⊂ p.1 ∧ p.1 \ p.2 ∈ 𝒞

/-- Step 1: `n` operations for each pair of a cluster of `X* ∪ {S}` and a cluster of `X*`. -/
def tripartitionOperations (𝒞 : Finset (Finset X)) : ℕ :=
  Fintype.card X * #((insert univ 𝒞) ×ˢ 𝒞)

/-- Step 2: `n` operations for each pair of an allowed tripartition and a node of a gene tree. -/
def weightOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒞 : Finset (Finset X)) : ℕ :=
  Fintype.card X * (#(allowedTripartitions 𝒞) * ∑ i, #(vertices (𝒯 i)))

/-- Step 3: one operation for each `A'` of `X*` strictly inside a cluster `A` of `X* ∪ {S}`. -/
def recursionOperations (𝒞 : Finset (Finset X)) : ℕ :=
  ∑ A ∈ insert univ 𝒞, #(𝒞.filter fun A' => A' ⊂ A)

/-- The operations of ASTRAL on the gene trees `𝒯` with the allowed clusters `𝒞 = X*`. -/
def astralOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒞 : Finset (Finset X)) : ℕ :=
  tripartitionOperations 𝒞 + weightOperations 𝒯 𝒞 + recursionOperations 𝒞

end Trees

end AstralChallenge
-- END SHARED DEFINITIONS

universe u

namespace AstralChallenge

open Finset MeasureTheory Filter Topology Real
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 1, its optimality** (Mirarab et al. 2014, Section 2). -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) (hfeas : ∃ T, IsBinaryTree T ∧ DrawsFrom T 𝒳) :
    (∃ T, IsAstralOutput 𝒯 𝒳 T) ∧ ∀ T, IsAstralOutput 𝒯 𝒳 T → IsMQSSTOptimal 𝒯 𝒳 T := by
  sorry

/-- **Theorem 1, its running time** (Mirarab et al. 2014, Section 2; Supplement, Theorem 1). -/
theorem theorem1_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * #𝒳 ^ 2 * k := by
  sorry

/-- **Theorem 1, the default mode** (Mirarab et al. 2014, Section 2; Supplement, Corollary 1). -/
theorem theorem1_default {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) :
    #(defaultBipartitions 𝒯) ≤ 2 * Fintype.card X * k ∧
      astralOperations 𝒯 (sides (defaultBipartitions 𝒯)) ≤ 72 * Fintype.card X ^ 4 * k ^ 3 := by
  sorry

/-- **Theorem 2, the exact version** (Mirarab et al. 2014, Section 2). -/
theorem theorem2_exact {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) allBipartitions (unroot σ.clusters)})
      atTop (𝓝 1) := by
  sorry

/-- **Theorem 2, the default mode** (Mirarab et al. 2014, Section 2). -/
theorem theorem2_default {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (defaultBipartitions (geneTrees G k ω))
      (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- A compared theorem: for every species tree, some probability space carries a sample of
independent gene trees from the multispecies coalescent on it, so that Theorem 2 is not vacuous. -/
theorem exists_isMSCSample {X : Type u} [Fintype X] [DecidableEq X] (σ : SpeciesTree X) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : ℕ → Ω → Finset (Finset X)), IsMSCSample σ P G := by
  sorry

/-- A compared theorem: for the species tree `((a,b):t,c)` on `a, b, c = 0, 1, 2`, the rooted gene
tree `((a,b),c)` has probability `1 - (2/3) e^{-t}`. -/
theorem rootedDist_three (σ : SpeciesTree (Fin 3))
    (hσ : σ.clusters = {univ, {0}, {1}, {2}, {0, 1}}) :
    σ.rootedDist id {univ, {0}, {1}, {2}, {0, 1}} = 1 - 2 / 3 * exp (-σ.length {0, 1}) := by
  sorry

/-- A compared theorem: if all the gene trees, at least one, are the same binary tree `T`, ASTRAL in
default mode returns `T`. -/
theorem returns_of_forall_eq {k : ℕ} (hk : 1 ≤ k) (𝒯 : Fin k → Finset (Finset X))
    {T : Finset (Finset X)} (hT : IsBinaryTree T) (h𝒯 : ∀ i, 𝒯 i = T) :
    Returns 𝒯 (defaultBipartitions 𝒯) T := by
  sorry

end AstralChallenge
