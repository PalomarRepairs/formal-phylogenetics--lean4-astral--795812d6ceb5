module

public import Astral.Approach.Theorem1
public import Astral.Approach.Coalescent
public import Mathlib.Probability.StrongLaw
public import Phylogenetics.NMSC.SpeciesTree
public import Phylogenetics.NMSC.Basic
public import Phylogenetics.Network.OfHierarchy
public import Allman2011.Model
public import Phylogenetics.MSC.History

/-!
# Theorem 2: statistical consistency

Mirarab et al. 2014, Section 2, Theorem 2: "ASTRAL is a statistically consistent estimator of the
species tree topology under the multi-species coalescent model, even when run in default mode–so
that `𝒳` is the set of bipartitions from the input gene trees." The proof sketch: each quartet
topology of the species tree `T*` is the most probable (`Astral.quartet_prob_lt`), so with high
probability it is the most frequent among the gene trees, and the score `C_𝒯(T)` attains its unique
maximum at `T = T*` (`unique_max`); ASTRAL run exactly solves MQSST. In default mode, with high
probability one of the gene trees has the topology of `T*` (`gene_tree_eq`), so that `𝒳` holds all
its bipartitions, and ASTRAL returns `T*`.

## Conventions

* Statistical consistency: the probability that ASTRAL returns the unrooted topology of the
  species tree, whatever its rule for breaking ties (`Astral.Returns`), tends to `1` as the number
  of gene trees grows.
* The species tree is binary: ASTRAL returns binary trees (the paper takes it for granted).
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics Phylogenetics.TreeMetric MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Frequencies of gene trees -/

/-- **The strong law of large numbers for gene trees.** The frequency among the first `k` gene trees
of any property converges almost surely to its probability. -/
theorem ae_tendsto_freq {σ : SpeciesTree X} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)} (hG : IsMSCSample σ P G)
    (Φ : Finset (Finset X) → Prop) [DecidablePred Φ] :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => (#((range k).filter fun i => Φ (G i ω)) : ℝ) / k) atTop
      (𝓝 (∑ g, if Φ g then σ.rootedDist id g else 0)) := by
  let mS : MeasurableSpace (Finset (Finset X)) := ⊤
  have : DiscreteMeasurableSpace (Finset (Finset X)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hmeas : ∀ i, Measurable (G i) := fun i => measurable_to_countable' (hG.measurable i)
  have hsing : ∀ i (g : Finset (Finset X)), P (G i ⁻¹' {g}) = P (G 0 ⁻¹' {g}) := by
    intro i g
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    have h1 := hG.law i g
    have h2 := hG.law 0 g
    simp only [Measure.real] at h1 h2
    rw [h1, h2]
  have hident : ∀ i, IdentDistrib (G i) (G 0) P P := fun i =>
    ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, Measure.ext_iff_singleton.2 fun g => by
      rw [Measure.map_apply (hmeas i) (measurableSet_singleton g),
        Measure.map_apply (hmeas 0) (measurableSet_singleton g), hsing]⟩
  have hind : ∀ i j, i ≠ j → IndepFun (G i) (G j) P := by
    intro i j hij
    rw [indepFun_iff_map_prod_eq_prod_map_map (hmeas i).aemeasurable (hmeas j).aemeasurable]
    refine Measure.ext_iff_singleton.2 fun ⟨g, h⟩ => ?_
    have hprod : ({(g, h)} : Set (Finset (Finset X) × Finset (Finset X))) = {g} ×ˢ {h} :=
      Set.singleton_prod_singleton.symm
    rw [Measure.map_apply ((hmeas i).prodMk (hmeas j)) (measurableSet_singleton _), hprod,
      Measure.prod_prod, Measure.map_apply (hmeas i) (measurableSet_singleton g),
      Measure.map_apply (hmeas j) (measurableSet_singleton h)]
    have hji : j ≠ i := Ne.symm hij
    have := hG.indep {i, j} (fun n => if n = i then g else h)
    rw [prod_pair hij] at this
    simp only [↓reduceIte, hji] at this
    rw [← this]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, mem_insert, mem_singleton,
      Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ n (rfl | rfl)
      · simpa using h1
      · simpa [hji] using h2
    · intro hn
      have h1 := hn i (Or.inl rfl)
      have h2 := hn j (Or.inr rfl)
      simp only [↓reduceIte, hji] at h1 h2
      exact ⟨h1, h2⟩
  let f : Finset (Finset X) → ℝ := fun g => if Φ g then 1 else 0
  have hf : Measurable f := Measurable.of_discrete
  let Y : ℕ → Ω → ℝ := fun i => f ∘ G i
  have hint : Integrable (Y 0) P := by
    refine Integrable.of_bound (hf.comp (hmeas 0)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    simp only [Y, f, Function.comp]
    split_ifs <;> simp
  have hmean : ∫ ω, Y 0 ω ∂P = ∑ g, if Φ g then σ.rootedDist id g else 0 := by
    have h1 : ∫ ω, Y 0 ω ∂P = ∫ g, f g ∂(P.map (G 0)) :=
      (integral_map (hmeas 0).aemeasurable hf.aestronglyMeasurable).symm
    rw [h1, integral_fintype (f := f) Integrable.of_finite]
    refine sum_congr rfl fun g _ => ?_
    rw [map_measureReal_apply (hmeas 0) (measurableSet_singleton g), hG.law 0 g]
    simp only [f, smul_eq_mul]
    split_ifs <;> simp
  have hlaw := strong_law_ae_real Y hint
    (fun i j hij => (hind i j hij).comp hf hf) (fun i => (hident i).comp hf)
  filter_upwards [hlaw] with ω hω
  rw [hmean] at hω
  refine hω.congr fun k => ?_
  congr 1
  simp only [Y, f, Function.comp]
  exact sum_boole _ _

/-- What holds almost surely for all large `k` holds with probability tending to `1`. -/
theorem tendsto_measure_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (h : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ E k) :
    Tendsto (fun k => P (E k)) atTop (𝓝 1) := by
  let A : ℕ → Set Ω := fun k => {ω | ∀ j, k ≤ j → ω ∈ E j}
  have hmono : Monotone A := fun k k' hkk' ω hω j hj => hω j (hkk'.trans hj)
  have hU : P (⋃ k, A k) = 1 := by
    refine le_antisymm prob_le_one ?_
    have hnull : P (⋃ k, A k)ᶜ = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
      simp only [Set.mem_ofPred_eq, eventually_atTop, not_exists]
      exact fun k hk => hω k hk
    calc (1 : ENNReal) = P Set.univ := measure_univ.symm
      _ ≤ P (⋃ k, A k) + P (⋃ k, A k)ᶜ := by
          rw [← Set.union_compl_self (⋃ k, A k)]
          exact measure_union_le _ _
      _ = P (⋃ k, A k) := by rw [hnull, add_zero]
  have hA := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hA tendsto_const_nhds (fun k => ?_)
    (fun k => prob_le_one)
  exact measure_mono fun ω hω => hω k le_rfl

/-- The weights of ASTRAL's input: the number of the first `k` gene trees that display `q`. -/
theorem geneWeight_geneTrees {Ω : Type*} (G : ℕ → Ω → Finset (Finset X)) (k : ℕ) (ω : Ω)
    (q : QuartetTree X) :
    geneWeight (geneTrees G k ω) q = (#((range k).filter fun i => Displays (unroot (G i ω)) q) : ℝ) := by
  unfold geneWeight quartetCount geneTrees
  congr 1
  rw [card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if Displays (unroot (G i ω)) q then 1 else 0) k

/-- **The quartet trees of the species tree are the most frequent** (Mirarab et al. 2014, proof of
Theorem 2: each quartet topology of the species tree will "appear with greater frequency"). Almost
surely, for all large `k`, each quartet tree of a binary species tree is displayed by more of the first
`k` gene trees than either of its alternatives. -/
theorem ae_eventually_margin {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ s r : QuartetTree X, Displays (unroot σ.clusters) s →
      r ∈ s.alternatives → geneWeight (geneTrees G k ω) r < geneWeight (geneTrees G k ω) s := by
  have hall : ∀ᵐ ω ∂P, ∀ q : QuartetTree X, Tendsto (fun k : ℕ =>
      (#((range k).filter fun i => Displays (unroot (G i ω)) q) : ℝ) / k) atTop
        (𝓝 (displayCF (σ.rootedDist id) unroot q)) :=
    ae_all_iff.2 fun q => ae_tendsto_freq hG (fun g => Displays (unroot g) q)
  filter_upwards [hall] with ω hω
  refine eventually_all.2 fun s => eventually_all.2 fun r => ?_
  by_cases hs : Displays (unroot σ.clusters) s
  · by_cases hr : r ∈ s.alternatives
    · have hlt := quartet_prob_lt hσ hs hr
      have hev := ((hω s).sub (hω r)).eventually (lt_mem_nhds (sub_pos.2 hlt))
      filter_upwards [hev, eventually_gt_atTop 0] with k hk hk0
      intro _ _
      rw [geneWeight_geneTrees, geneWeight_geneTrees]
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
      rw [sub_pos, div_lt_div_iff_of_pos_right hkpos] at hk
      exact hk
    · exact Eventually.of_forall fun _ _ h => absurd h hr
  · exact Eventually.of_forall fun _ h => absurd h hs

/-- **The unique maximum, from the margins.** If each quartet tree of a binary tree `T*` has a larger
weight than either of its alternatives, then `T*` has a larger score than every other binary tree. -/
theorem score_lt_of_margin {k : ℕ} {𝒯 : Fin k → Finset (Finset X)} {Tstar : Finset (Finset X)}
    (hTs : IsBinaryTree Tstar)
    (hm : ∀ s r : QuartetTree X, Displays Tstar s → r ∈ s.alternatives →
      geneWeight 𝒯 r < geneWeight 𝒯 s)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) (hne : T ≠ Tstar) : score 𝒯 T < score 𝒯 Tstar := by
  have hUs := hTs.isUnrootedTree
  have hU := hT.isUnrootedTree
  -- the quartet tree of `T*` on the four species of `q`
  let star : QuartetTree X → QuartetTree X := fun q => (hTs.exists_displays q.card_taxa).choose
  have hstar : ∀ q, star q ∈ treesOn q.taxa ∧ Displays Tstar (star q) := fun q =>
    (hTs.exists_displays q.card_taxa).choose_spec
  have hle : ∀ q, Displays T q → geneWeight 𝒯 q ≤ geneWeight 𝒯 (star q) := fun q _ => by
    by_cases h : q = star q
    · rw [← h]
    · refine (hm (star q) q (hstar q).2 (QuartetTree.mem_alternatives.2
        ⟨(mem_treesOn.1 (hstar q).1).symm, h⟩)).le
  -- `T` misses a quartet tree of `T*`
  obtain ⟨q₀, hq₀, hq₀'⟩ : ∃ q, Displays T q ∧ ¬ Displays Tstar q := by
    by_contra hno
    push Not at hno
    exact hne (eq_of_forall_displays hT hTs hno)
  have hq₀s : q₀ ≠ star q₀ := fun h => hq₀' (h ▸ (hstar q₀).2)
  unfold score quartetSupport
  rw [← sum_filter, ← sum_filter]
  calc ∑ q ∈ univ.filter (fun q => Displays T q), geneWeight 𝒯 q
      < ∑ q ∈ univ.filter (fun q => Displays T q), geneWeight 𝒯 (star q) := by
        refine sum_lt_sum (fun q hq => hle q (mem_filter.1 hq).2) ⟨q₀, mem_filter.2 ⟨mem_univ _, hq₀⟩,
          ?_⟩
        exact hm (star q₀) q₀ (hstar q₀).2 (QuartetTree.mem_alternatives.2
          ⟨(mem_treesOn.1 (hstar q₀).1).symm, hq₀s⟩)
    _ = ∑ q ∈ univ.filter (fun q => Displays Tstar q), geneWeight 𝒯 q := by
        refine sum_bij (fun q _ => star q) (fun q _ => mem_filter.2 ⟨mem_univ _, (hstar q).2⟩)
          (fun q hq q' hq' h => ?_) (fun q' hq' => ?_) (fun _ _ => rfl)
        · have ht : q.taxa = q'.taxa := by
            rw [← mem_treesOn.1 (hstar q).1, ← mem_treesOn.1 (hstar q').1, h]
          exact hU.displays_unique (mem_filter.1 hq).2 (mem_filter.1 hq').2 ht
        · obtain ⟨q, hq, hdq⟩ := hT.exists_displays q'.card_taxa
          refine ⟨q, mem_filter.2 ⟨mem_univ _, hdq⟩, ?_⟩
          have ht : (star q).taxa = q'.taxa := by
            rw [mem_treesOn.1 (hstar q).1, mem_treesOn.1 hq]
          exact hUs.displays_unique (hstar q).2 (mem_filter.1 hq').2 ht

/-- The topology of the species tree has positive probability as a gene tree. -/
theorem pos_prob_matching {σ : SpeciesTree X} (hσ : σ.IsBinary) :
    0 < ∑ g, if unroot g = unroot σ.clusters then σ.rootedDist id g else 0 := by
  have hne : Nonempty X := by
    obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
    exact ⟨x⟩
  have hnn : ∀ g, 0 ≤ (if unroot g = unroot σ.clusters then σ.rootedDist id g else 0) := fun g => by
    split_ifs
    · exact Allman2011.rootedDist_nonneg σ id g
    · exact le_rfl
  by_cases hX : 2 ≤ Fintype.card X
  · have hpos : 0 < σ.rootedDist id σ.clusters := by
      rw [σ.rootedDist_eq_geneTreeDist (le_refl 0)]
      exact geneTreeDist_pos (hierarchyNetwork_isPhylogenetic σ.clusters σ.isHierarchy hX)
        σ.isMetric_hierarchyMetric
        ⟨le_rfl, zero_le_one⟩ ⟨σ.isHierarchy, hσ⟩
    calc (0 : ℝ) < σ.rootedDist id σ.clusters := hpos
      _ = if unroot σ.clusters = unroot σ.clusters then σ.rootedDist id σ.clusters else 0 := by simp
      _ ≤ _ := single_le_sum (fun g _ => hnn g) (mem_univ σ.clusters)
  · -- one species: every gene tree has the empty unrooted tree
    have hempty : ∀ g, σ.rootedDist id g ≠ 0 → unroot g = unroot σ.clusters := by
      intro g hg
      obtain ⟨hgH, -⟩ := model_rootedDist_support σ id hg
      rw [eq_empty_of_card_lt_two (by omega) ⟨g, hgH, rfl⟩,
        eq_empty_of_card_lt_two (by omega) ⟨σ.clusters, σ.isHierarchy, rfl⟩]
    have : (∑ g, if unroot g = unroot σ.clusters then σ.rootedDist id g else 0) =
        ∑ g, σ.rootedDist id g := by
      refine sum_congr rfl fun g _ => ?_
      by_cases hg : σ.rootedDist id g = 0
      · simp [hg]
      · simp [hempty g hg]
    rw [this, Allman2011.rootedDist_sum]
    exact one_pos

/-- Almost surely, every gene tree is a binary rooted tree on the species. -/
theorem ae_isBinaryHierarchy {σ : SpeciesTree X} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)} (hG : IsMSCSample σ P G) :
    ∀ᵐ ω ∂P, ∀ i, IsBinaryHierarchy (G i ω) := by
  have hne : Nonempty X := by
    obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
    exact ⟨x⟩
  refine ae_all_iff.2 fun i => ?_
  rw [ae_iff]
  have hsub : {ω | ¬ IsBinaryHierarchy (G i ω)} ⊆
      ⋃ g ∈ ((univ.filter fun g : Finset (Finset X) => ¬ IsBinaryHierarchy g : Finset _) :
        Set (Finset (Finset X))), G i ⁻¹' {g} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, coe_filter, mem_univ,
      true_and, Set.mem_ofPred_eq]
    exact ⟨G i ω, hω, rfl⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff (Set.toFinite _).countable).2 fun g hg => ?_)
  have h := hG.law i g
  have hz : σ.rootedDist id g = 0 := by
    by_contra hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
    exact hg (model_rootedDist_support σ id hz)
  rw [hz] at h
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h

/-- **A gene tree with the topology of the species tree**, almost surely for all large `k`. -/
theorem ae_eventually_gene_tree {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ i < k, unroot (G i ω) = unroot σ.clusters := by
  filter_upwards [ae_tendsto_freq hG (fun g => unroot g = unroot σ.clusters)] with ω hω
  filter_upwards [hω.eventually (lt_mem_nhds (pos_prob_matching hσ))] with k hk
  rcases div_pos_iff.1 hk with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨i, hi⟩ := card_pos.1 (by exact_mod_cast h)
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    exact ⟨i, mem_range.1 hi1, hi2⟩
  · exact absurd h (not_lt.2 (Nat.cast_nonneg _))

/-- **The unique maximum** (`thm2:unique`, Mirarab et al. 2014, proof of Theorem 2). With high
probability, the score `C_𝒯(T)` of the unrooted species tree is larger than that of every other
binary tree: almost surely this holds for all large `k`, so its probability tends to one. -/
theorem unique_max {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    (∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
      score (geneTrees G k ω) T < score (geneTrees G k ω) (unroot σ.clusters)) ∧
    Tendsto (fun k => P {ω | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
      score (geneTrees G k ω) T < score (geneTrees G k ω) (unroot σ.clusters)}) atTop (𝓝 1) := by
  have h : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
      score (geneTrees G k ω) T < score (geneTrees G k ω) (unroot σ.clusters) := by
    filter_upwards [ae_eventually_margin hσ hG] with ω hω
    filter_upwards [hω] with k hk
    exact fun T hT hne => score_lt_of_margin
      (isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩) hk hT hne
  exact ⟨h, tendsto_measure_of_ae_eventually h⟩

/-- **A gene tree with the topology of the species tree** (`thm2:gene-tree`, Mirarab et al. 2014,
proof of Theorem 2). With high probability, one of the gene trees is topologically identical to the
species tree (almost surely, for all large `k`), so that the bipartitions of the default mode hold
all its bipartitions. -/
theorem gene_tree_eq {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    (∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ i < k, unroot (G i ω) = unroot σ.clusters) ∧
    Tendsto (fun k => P {ω | ∃ i < k, unroot (G i ω) = unroot σ.clusters}) atTop (𝓝 1) ∧
      ∀ k ω, (∃ i < k, unroot (G i ω) = unroot σ.clusters) →
        DrawsFrom (unroot σ.clusters) (defaultBipartitions (geneTrees G k ω)) := by
  refine ⟨ae_eventually_gene_tree hσ hG,
    tendsto_measure_of_ae_eventually (ae_eventually_gene_tree hσ hG), ?_⟩
  rintro k ω ⟨i, hi, he⟩ A hA
  exact mem_image.2 ⟨A, mem_biUnion.2 ⟨⟨i, hi⟩, mem_univ _, by simp only [geneTrees]; rw [he]; exact hA⟩,
    rfl⟩

/-- **Theorem 2, the exact version** (`thm2`, Mirarab et al. 2014, Section 2). ASTRAL run exactly
is a statistically consistent estimator of the unrooted species tree topology under the
multispecies coalescent. -/
theorem theorem2_exact {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) allBipartitions (unroot σ.clusters)})
      atTop (𝓝 1) := by
  have hne : Nonempty X := by
    obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
    exact ⟨x⟩
  have hTs : IsBinaryTree (unroot σ.clusters) :=
    isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩
  refine tendsto_measure_of_ae_eventually ?_
  filter_upwards [(unique_max hσ hG).1] with ω hω
  filter_upwards [hω] with k hk
  obtain ⟨hex, hopt⟩ := exact_version (geneTrees G k ω)
  refine ⟨hex, fun T hT => ?_⟩
  by_contra hne'
  have hlt := hk T (hopt T hT).1 hne'
  have hle := (hopt T hT).2 _ hTs
  unfold score at hlt
  linarith

/-- **Theorem 2, the default mode** (`thm2`, Mirarab et al. 2014, Section 2). ASTRAL run in default
mode, with the bipartitions of the input gene trees, is a statistically consistent estimator of the
unrooted species tree topology under the multispecies coalescent. -/
theorem theorem2_default {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (defaultBipartitions (geneTrees G k ω))
      (unroot σ.clusters)}) atTop (𝓝 1) := by
  have hTs : IsBinaryTree (unroot σ.clusters) :=
    isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩
  refine tendsto_measure_of_ae_eventually ?_
  filter_upwards [(unique_max hσ hG).1, (gene_tree_eq hσ hG).1,
    ae_isBinaryHierarchy hG] with ω hω hω' hH
  filter_upwards [hω, hω'] with k hk hk'
  have hU : ∀ i : Fin k, IsUnrootedTree (geneTrees G k ω i) := fun i => ⟨G i ω, (hH i).1, rfl⟩
  have hdraw := (gene_tree_eq hσ hG).2.2 k ω hk'
  obtain ⟨hex, hopt⟩ := theorem1 (geneTrees G k ω)
    (isBipartition_of_mem_defaultBipartitions hU) ⟨_, hTs, hdraw⟩
  refine ⟨hex, fun T hT => ?_⟩
  by_contra hne'
  have hO := hopt T hT
  have hlt := hk T hO.isBinaryTree hne'
  have hle := hO.le _ hTs hdraw
  linarith

/-- The species tree `{ab|cde, abc|de}` on `a, b, c, d, e = 0, …, 4`, by the sides of its splits. -/
def noteSpeciesTree : Finset (Finset (Fin 5)) :=
  {{0, 1}, {2, 3, 4}, {0, 1, 2}, {3, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
    {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}

/-- The gene tree `{ab|cde, abd|ce}`. -/
def noteGeneTree₁ : Finset (Finset (Fin 5)) :=
  {{0, 1}, {2, 3, 4}, {0, 1, 3}, {2, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
    {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}

/-- The gene tree `{ac|bde, abc|de}`. -/
def noteGeneTree₂ : Finset (Finset (Fin 5)) :=
  {{0, 2}, {1, 3, 4}, {0, 1, 2}, {3, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
    {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}

/-- **All the bipartitions of `T*` without `T*`** (`thm2-note`, Mirarab et al. 2014, proof of
Theorem 2: "`𝒳` may contain all the bipartitions from `T*` even without having `T*` among its gene
trees"). The bipartitions of the gene trees `{ab|cde, abd|ce}` and `{ac|bde, abc|de}` hold those of
the binary tree `{ab|cde, abc|de}`, which is neither of them. -/
theorem thm2_note :
    IsBinaryTree noteSpeciesTree ∧ IsBinaryTree noteGeneTree₁ ∧ IsBinaryTree noteGeneTree₂ ∧
      noteGeneTree₁ ≠ noteSpeciesTree ∧ noteGeneTree₂ ≠ noteSpeciesTree ∧
      DrawsFrom noteSpeciesTree (defaultBipartitions ![noteGeneTree₁, noteGeneTree₂]) := by
  refine ⟨⟨{univ, {0, 1, 2}, {0, 1}, {3, 4}, {0}, {1}, {2}, {3}, {4}},
      by unfold IsHierarchy; decide, by unfold unroot noteSpeciesTree; decide,
      by unfold childClusters; decide⟩,
    ⟨{univ, {0, 1, 3}, {0, 1}, {2, 4}, {0}, {1}, {2}, {3}, {4}},
      by unfold IsHierarchy; decide, by unfold unroot noteGeneTree₁; decide,
      by unfold childClusters; decide⟩,
    ⟨{univ, {0, 1, 2}, {0, 2}, {3, 4}, {0}, {1}, {2}, {3}, {4}},
      by unfold IsHierarchy; decide, by unfold unroot noteGeneTree₂; decide,
      by unfold childClusters; decide⟩,
    by decide, by decide, ?_⟩
  unfold DrawsFrom defaultBipartitions bipartition noteSpeciesTree noteGeneTree₁ noteGeneTree₂
  decide

end Astral
