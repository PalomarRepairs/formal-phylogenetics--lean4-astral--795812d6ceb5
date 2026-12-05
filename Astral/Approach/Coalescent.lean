module

public import Astral.Approach.MQSST
public import Astral.External.Degnan2013.FourTaxa
public import Phylogenetics.MSC.Defs
public import Mathlib.Probability.Independence.Basic
public import Astral.External.Allman2011.Lemma5
public import Allman2011.Model
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Phylogenetics.MSC.Small

/-!
# Gene trees under the multispecies coalescent

The model of Mirarab et al. 2014, Theorem 2: gene trees evolve independently within the species
tree under the multispecies coalescent, with one lineage per species; ASTRAL takes their unrooted
topologies as input. The proof of Theorem 2 begins: "Unrooted quartet trees do not have anomaly
zones (Degnan, 2013); therefore ... each quartet topology induced by the species tree will have
higher probability than either of the two alternative topologies."

## Conventions

* A species tree is `Phylogenetics.SpeciesTree`: a rooted tree with positive lengths, in coalescent
  units, on its edges below the root. A rooted gene tree is the set of its clusters; its law is
  `Phylogenetics.SpeciesTree.rootedDist σ id`.
* `IsMSCSample σ P G`: the random rooted gene trees `G 0, G 1, …` on the probability space `(Ω, P)`
  are independent, each with the law of the multispecies coalescent on `σ`. ASTRAL's input after
  `k` genes is `geneTrees G k ω`, the unrooted topologies of the first `k`.
* The probability that a gene tree induces the quartet tree `s` is
  `Phylogenetics.displayCF (σ.rootedDist id) unroot s`.
-/

@[expose] public noncomputable section

universe u

namespace Astral

open Finset Phylogenetics MeasureTheory
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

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

/-- Samples exist: for every species tree, some probability space carries a sequence of independent
gene trees from the multispecies coalescent on it (the product of copies of its law), so that the
statements about samples are not vacuous. -/
theorem exists_isMSCSample {X : Type u} [Fintype X] [DecidableEq X] (σ : SpeciesTree X) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : ℕ → Ω → Finset (Finset X)), IsMSCSample σ P G := by
  let mS : MeasurableSpace (Finset (Finset X)) := ⊤
  have hsum : ∑ g, ENNReal.ofReal (σ.rootedDist id g) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => Allman2011.rootedDist_nonneg σ id g),
      Allman2011.rootedDist_sum, ENNReal.ofReal_one]
  let μ : Measure (Finset (Finset X)) := (PMF.ofFintype _ hsum).toMeasure
  have hmeas : ∀ g : Finset (Finset X), MeasurableSet ({g} : Set (Finset (Finset X))) := fun _ =>
    MeasurableSpace.measurableSet_top
  have hμ : ∀ g, μ {g} = ENNReal.ofReal (σ.rootedDist id g) := fun g => by
    simp only [μ]
    rw [PMF.toMeasure_apply_singleton _ _ (hmeas g), PMF.ofFintype_apply]
  -- the coordinates of the product
  have hcyl : ∀ (s : Finset ℕ) (g : ℕ → Finset (Finset X)),
      (⋂ i ∈ s, (fun ω : ℕ → Finset (Finset X) => ω i) ⁻¹' {g i}) = Set.pi (↑s) fun i => {g i} := by
    intro s g
    ext ω
    simp [Set.mem_pi]
  have hcoord : ∀ i g, Measure.infinitePi (fun _ : ℕ => μ)
      ((fun ω : ℕ → Finset (Finset X) => ω i) ⁻¹' {g}) = μ {g} := by
    intro i g
    have := hcyl {i} fun _ => g
    simp only [mem_singleton, Set.iInter_iInter_eq_left] at this
    rw [this, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun j _ => hmeas g), prod_singleton]
  refine ⟨ℕ → Finset (Finset X), MeasurableSpace.pi, Measure.infinitePi fun _ => μ, inferInstance,
    fun i ω => ω i, fun i g => (hmeas g).preimage (measurable_pi_apply i), fun s g => ?_,
    fun i g => ?_⟩
  · rw [hcyl, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun i _ => hmeas (g i))]
    exact prod_congr rfl fun i _ => (hcoord i (g i)).symm
  · rw [Measure.real, hcoord, hμ, ENNReal.toReal_ofReal (Allman2011.rootedDist_nonneg σ id g)]

/-- ASTRAL's input after `k` genes: the unrooted topologies of the first `k` gene trees. -/
def geneTrees {Ω : Type*} (G : ℕ → Ω → Finset (Finset X)) (k : ℕ) (ω : Ω) :
    Fin k → Finset (Finset X) :=
  fun i => unroot (G i ω)

/-- The probability that a gene tree displays `x`, as a sum over unrooted gene trees. -/
theorem displayCF_eq_sum (σ : SpeciesTree X) (x : QuartetTree X) :
    displayCF (σ.rootedDist id) unroot x =
      ∑ T, if Displays T x then σ.unrootedDist id T else 0 := by
  unfold displayCF SpeciesTree.unrootedDist
  have h : ∀ T : Finset (Finset X), (if Displays T x then
      ∑ G, (if unroot G = T then σ.rootedDist id G else 0) else 0) =
      ∑ G, if unroot G = T ∧ Displays T x then σ.rootedDist id G else 0 := by
    intro T
    split_ifs with hT
    · exact sum_congr rfl fun G _ => by simp [hT]
    · simp [hT]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [Finset.sum_eq_single (unroot G)]
  · simp
  · intro T _ hT
    rw [ite_eq_right]
    exact fun h => hT h.1.symm
  · simp

omit [Fintype X] in
/-- Two sets have the same trace on `S` exactly when they have the same restriction to `S`. -/
theorem subtype_eq_subtype_iff (S A B : Finset X) :
    A.subtype (· ∈ S) = B.subtype (· ∈ S) ↔ A ∩ S = B ∩ S := by
  rw [← filter_mem_eq_inter, ← filter_mem_eq_inter, ← subtype_map, ← subtype_map]
  exact (map_inj).symm

/-- A cherry `P` on four species `S`, as a quartet tree on the subtype `S`. -/
def toSubtype (S : Finset X) (hS : #S = 4) (P : Finset X) (hP : P ⊆ S) (h2 : #P = 2) :
    QuartetTree S :=
  quartetOfCherry univ (P.subtype (· ∈ S)) (by rw [card_univ, Fintype.card_coe, hS])
    (subset_univ _) (by rw [card_subtype, filter_mem_eq_inter, inter_eq_left.2 hP, h2])

/-- **Displaying, through the restriction to four species.** A family of sides displays a quartet
tree on `S` exactly when its restriction to `S` displays it. -/
theorem displays_restrictSplits_iff {S : Finset X} (hS : #S = 4) (T : Finset (Finset X))
    {x : QuartetTree X} (hx : x.taxa = S) {P : Finset X} (hP : P ∈ x.val) :
    Displays (restrictSplits S T) (toSubtype S hS P (hx ▸ x.subset_taxa hP) (x.card_of_mem hP)) ↔
      Displays T x := by
  have hPS : P ⊆ S := hx ▸ x.subset_taxa hP
  have hval := x.eq_pair_of_mem hP
  rw [hx] at hval
  have hcomp : (univ : Finset S) \ P.subtype (· ∈ S) = (S \ P).subtype (· ∈ S) := by
    ext ⟨y, hy⟩
    simp [hy]
  unfold Displays
  simp only [toSubtype, quartetOfCherry_taxa, inter_univ, quartetOfCherry_val, mem_insert,
    mem_singleton, mem_restrictSplits]
  rw [hcomp]
  constructor
  · rintro ⟨C, ⟨A, hA, -, -, rfl⟩, h⟩
    refine ⟨A, hA, ?_⟩
    rw [hx, hval]
    rcases h with h | h
    · rw [subtype_eq_subtype_iff, inter_eq_left.2 hPS] at h
      rw [h]
      simp
    · rw [subtype_eq_subtype_iff, inter_eq_left.2 sdiff_subset] at h
      rw [h]
      simp
  · rintro ⟨A, hA, h⟩
    rw [hx, hval] at h
    have hne : ∀ {D : Finset X}, D ∈ ({P, S \ P} : Finset (Finset X)) → D.Nonempty := by
      intro D hD
      rw [← hval] at hD
      rw [← card_pos, x.card_of_mem hD]
      norm_num
    have hA1 : (A ∩ S).Nonempty := hne h
    have hA2 : (Aᶜ ∩ S).Nonempty := by
      have : S \ (A ∩ S) ∈ ({P, S \ P} : Finset (Finset X)) := by
        rcases mem_insert.1 h with h | h
        · rw [h]
          simp
        · rw [mem_singleton.1 h, sdiff_sdiff_right_self, inter_eq_right.2 hPS]
          simp
      obtain ⟨y, hy⟩ := hne this
      exact ⟨y, mem_inter.2 ⟨mem_compl.2 fun h' => (mem_sdiff.1 hy).2 (mem_inter.2 ⟨h', (mem_sdiff.1 hy).1⟩),
        (mem_sdiff.1 hy).1⟩⟩
    refine ⟨_, ⟨A, hA, hA1, hA2, rfl⟩, ?_⟩
    rcases mem_insert.1 h with h | h
    · left
      rw [subtype_eq_subtype_iff, h, inter_eq_left.2 hPS]
    · right
      rw [subtype_eq_subtype_iff, mem_singleton.1 h, inter_eq_left.2 sdiff_subset]

/-- **Marginalization**, by Lemma 5 of Allman, Degnan, Rhodes 2011 (`External.Allman2011.lemma5`).
The probability that a gene tree displays a quartet tree on the four species `S` is the probability
that a gene tree of the species tree restricted to `S` displays it. -/
theorem sum_displays_eq_restrict (σ : SpeciesTree X) {S : Finset X} (hS : #S = 4)
    (hSne : S.Nonempty) {x : QuartetTree X} (hx : x.taxa = S) {P : Finset X} (hP : P ∈ x.val) :
    (∑ T, if Displays T x then σ.unrootedDist id T else 0) =
      ∑ T', if Displays T' (toSubtype S hS P (hx ▸ x.subset_taxa hP) (x.card_of_mem hP)) then
        (σ.restrict S hSne).unrootedDist id T' else 0 := by
  simp_rw [External.Allman2011.lemma5 σ S hSne]
  have h : ∀ T' : Finset (Finset S),
      (if Displays T' (toSubtype S hS P (hx ▸ x.subset_taxa hP) (x.card_of_mem hP)) then
        ∑ T, (if restrictSplits S T = T' then σ.unrootedDist id T else 0) else 0) =
      ∑ T, if restrictSplits S T = T' ∧
          Displays T' (toSubtype S hS P (hx ▸ x.subset_taxa hP) (x.card_of_mem hP)) then
        σ.unrootedDist id T else 0 := by
    intro T'
    split_ifs with hT
    · exact sum_congr rfl fun T _ => by simp [hT]
    · simp [hT]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single (restrictSplits S T)]
  · simp only [true_and]
    exact if_congr (displays_restrictSplits_iff hS T hx hP).symm rfl rfl
  · intro T' _ hT'
    rw [ite_eq_right]
    exact fun h => hT' h.1.symm
  · simp

/-- On four species, the tree with the split `P | Pᶜ` displays the quartet tree with the cherry
`P`. -/
theorem displays_treeOfClusters {Y : Type*} [Fintype Y] [DecidableEq Y] (hY : Fintype.card Y = 4)
    (y : QuartetTree Y) {P : Finset Y} (hP : P ∈ y.val) : Displays (treeOfClusters {P}) y := by
  have hP2 := y.card_of_mem hP
  have hPne : P.Nonempty := card_pos.1 (by omega)
  have hPu : P ≠ univ := fun e => by
    rw [e, card_univ] at hP2
    omega
  have htaxa : y.taxa = univ := eq_univ_of_card _ (by rw [y.card_taxa, hY])
  exact ⟨P, (External.Degnan2013.mem_treeOfClusters_singleton (by omega) hPne hPu P).2 (Or.inl rfl),
    by rw [htaxa, inter_univ]; exact hP⟩

/-- On four species, the probability that a gene tree displays the quartet tree with the cherry `P`
is the probability of the unrooted gene tree with the split `P | Pᶜ`. -/
theorem four_sum_displays {Y : Type*} [Fintype Y] [DecidableEq Y] (hY : Fintype.card Y = 4)
    (τ : SpeciesTree Y) (y : QuartetTree Y) {P : Finset Y} (hP : P ∈ y.val) :
    (∑ T, if Displays T y then τ.unrootedDist id T else 0) = τ.unrootedDist id (treeOfClusters {P}) := by
  have hY2 : 2 ≤ Fintype.card Y := by omega
  have hP2 := y.card_of_mem hP
  have hPne : P.Nonempty := card_pos.1 (by omega)
  have hPu : P ≠ univ := fun e => by
    rw [e, card_univ] at hP2
    omega
  have htaxa : y.taxa = univ := eq_univ_of_card _ (by rw [y.card_taxa, hY])
  have hval : y.val = {P, Pᶜ} := by
    rw [y.eq_pair_of_mem hP, htaxa, ← compl_eq_univ_sdiff]
  have hdisp : Displays (treeOfClusters {P}) y := displays_treeOfClusters hY y hP
  rw [Finset.sum_eq_single (treeOfClusters {P})]
  · simp [hdisp]
  · intro T _ hT
    split_ifs with hD
    · by_contra hne
      have : ∃ B : Finset Y, #B = 2 ∧ T = treeOfClusters {B} := by
        by_contra hno
        push Not at hno
        exact hne (Allman2011.four_unrootedDist_eq_zero hY τ T fun B hB e => hno B hB e)
      obtain ⟨B, hB2, rfl⟩ := this
      obtain ⟨C, hC, hCy⟩ := hD
      rw [htaxa, inter_univ, hval] at hCy
      have hC2 : #C = 2 := by
        rcases mem_insert.1 hCy with rfl | h
        · exact hP2
        · rw [mem_singleton.1 h, card_compl, hY, hP2]
      have hBne : B.Nonempty := card_pos.1 (by omega)
      have hBu : B ≠ univ := fun e => by
        rw [e, card_univ] at hB2
        omega
      have hCc : #Cᶜ = 2 := by rw [card_compl, hY, hC2]
      rcases (External.Degnan2013.mem_treeOfClusters_singleton hY2 hBne hBu C).1 hC with
        rfl | rfl | h | h
      · rcases mem_insert.1 hCy with h | h
        · exact hT (by rw [h])
        · rw [mem_singleton.1 h] at hT
          exact hT (External.Degnan2013.treeOfClusters_compl hY2 hPne hPu)
      · rcases mem_insert.1 hCy with h | h
        · rw [← h, External.Degnan2013.treeOfClusters_compl hY2 hBne hBu] at hT
          exact hT rfl
        · have : B = P := by
            have := congrArg compl (mem_singleton.1 h)
            rwa [compl_compl, compl_compl] at this
          exact hT (by rw [this])
      · omega
      · omega
    · rfl
  · simp

/-- **The quartet trees of the species tree are the most probable** (`thm2:quartet`, Mirarab et al.
2014, proof of Theorem 2). For a binary species tree `σ`, each quartet tree induced by `σ` has
higher probability, as a quartet tree of a gene tree, than either of its two alternatives. The paper
applies Degnan's four-taxon statement (`External.Degnan2013.unrootedDist_lt_matching`) to each set
of four species; the gene trees restricted to four species follow the coalescent on the restricted
species tree by Lemma 5 of Allman, Degnan, Rhodes 2011 (`External.Allman2011.lemma5`), which the
paper uses without citing it. -/
theorem quartet_prob_lt {σ : SpeciesTree X} (hσ : σ.IsBinary) {s r : QuartetTree X}
    (hs : Displays (unroot σ.clusters) s) (hr : r ∈ s.alternatives) :
    displayCF (σ.rootedDist id) unroot r < displayCF (σ.rootedDist id) unroot s := by
  set S := s.taxa with hSdef
  have hS4 : #S = 4 := s.card_taxa
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hrS : r.taxa = S := (QuartetTree.mem_alternatives.1 hr).1
  have hrs : r ≠ s := (QuartetTree.mem_alternatives.1 hr).2
  obtain ⟨P, Q, hsv, -, -, -, -⟩ := s.exists_eq_pair
  have hP : P ∈ s.val := by rw [hsv]; simp
  obtain ⟨Pr, Qr, hrv, -, -, -, -⟩ := r.exists_eq_pair
  have hPr : Pr ∈ r.val := by rw [hrv]; simp
  have hτ : (σ.restrict S hSne).IsBinary := SpeciesTree.restrict_isBinary hσ S hSne
  have hY : Fintype.card S = 4 := by rw [Fintype.card_coe, hS4]
  -- the probabilities, on the species tree restricted to `S`
  have hr_eq : displayCF (σ.rootedDist id) unroot r = (σ.restrict S hSne).unrootedDist id
      (treeOfClusters {Pr.subtype (· ∈ S)}) := by
    rw [displayCF_eq_sum, sum_displays_eq_restrict σ hS4 hSne hrS hPr,
      four_sum_displays hY _ _ (P := Pr.subtype (· ∈ S)) (by simp [toSubtype])]
  have hs_eq : displayCF (σ.rootedDist id) unroot s = ∑ T', if Displays T'
      (toSubtype S hS4 P (s.subset_taxa hP) (s.card_of_mem hP)) then
        (σ.restrict S hSne).unrootedDist id T' else 0 := by
    rw [displayCF_eq_sum, sum_displays_eq_restrict σ hS4 hSne rfl hP]
  -- the species tree's own topology on `S` displays the quartet tree of `s`
  have hmatch : Displays (unroot (σ.restrict S hSne).clusters)
      (toSubtype S hS4 P (s.subset_taxa hP) (s.card_of_mem hP)) := by
    rw [SpeciesTree.restrict_unroot]
    exact (displays_restrictSplits_iff hS4 _ rfl hP).2 hs
  have hne : treeOfClusters {Pr.subtype (· ∈ S)} ≠ unroot (σ.restrict S hSne).clusters := by
    intro e
    have hd : Displays (unroot (σ.restrict S hSne).clusters)
        (toSubtype S hS4 Pr (hrS ▸ r.subset_taxa hPr) (r.card_of_mem hPr)) := by
      rw [← e]
      exact displays_treeOfClusters hY _ (by simp [toSubtype])
    rw [SpeciesTree.restrict_unroot] at hd
    have hdr := (displays_restrictSplits_iff hS4 _ hrS hPr).1 hd
    exact hrs (IsUnrootedTree.displays_unique ⟨σ.clusters, σ.isHierarchy, rfl⟩ hdr hs
      (by rw [hrS]))
  have hlt := External.Degnan2013.unrootedDist_lt_matching hY _ hτ hne
  have hle : (σ.restrict S hSne).unrootedDist id (unroot (σ.restrict S hSne).clusters) ≤
      ∑ T', if Displays T' (toSubtype S hS4 P (s.subset_taxa hP) (s.card_of_mem hP)) then
        (σ.restrict S hSne).unrootedDist id T' else 0 := by
    have := single_le_sum (f := fun T' => if Displays T'
        (toSubtype S hS4 P (s.subset_taxa hP) (s.card_of_mem hP)) then
          (σ.restrict S hSne).unrootedDist id T' else 0)
      (fun T' _ => by
        split_ifs
        · exact Allman2011.unrootedDist_nonneg _ _ _
        · exact le_rfl) (mem_univ (unroot (σ.restrict S hSne).clusters))
    simp only [hmatch, ↓reduceIte] at this
    exact this
  rw [hr_eq, hs_eq]
  linarith


end Astral
