module

public import Astral.External.LafondScornavacca2019.Construction
public import Astral.Basic.Finset
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Counting the quartet trees of the reduction

The score of a tree against the gene trees splits by the three kinds of quartet trees:

* those with two leaves of `W` or of `Z`: a tree displays at most those of each gene tree, which
  are the same for all augmented caterpillars (`bCount`), and an augmented caterpillar displays all
  of them;
* those with at most one leaf of `W` and `Z` together: at most `n⁴ + 2Nn³` for each gene tree;
* those with one leaf of each: for each leaf `w` of `W` and `z` of `Z`, the pairs `x, y` of
  elements, with `x` before `y` in the gene tree, for which the tree displays `wx|yz` (`Rel`).
-/

@[expose] public noncomputable section

namespace External.LafondScornavacca2019

open Finset Phylogenetics
open scoped Classical

variable {n N : ℕ}

/-! ### The quartet trees `wx|yz` -/

theorem wzq_taxa (i j : Fin N) {x y : Fin n} (hxy : x ≠ y) :
    (wzq i j x y hxy).taxa = {wl i, sp x, sp y, zl j} := by
  rw [wzq, quartetTree_taxa]

theorem wzq_taxa_inter_wSet (i j : Fin N) {x y : Fin n} (hxy : x ≠ y) :
    (wzq i j x y hxy).taxa ∩ wSet = {wl i} := by
  rw [wzq_taxa]
  ext b
  rcases b with x' | i' | j' <;> simp [wSet]

theorem wzq_taxa_inter_zSet (i j : Fin N) {x y : Fin n} (hxy : x ≠ y) :
    (wzq i j x y hxy).taxa ∩ zSet = {zl j} := by
  rw [wzq_taxa]
  ext b
  rcases b with x' | i' | j' <;> simp [zSet]

theorem isWZ_wzq (i j : Fin N) {x y : Fin n} (hxy : x ≠ y) : IsWZ (wzq i j x y hxy) := by
  rw [IsWZ, wzq_taxa_inter_wSet, wzq_taxa_inter_zSet, card_singleton, card_singleton]
  exact ⟨rfl, rfl⟩

theorem wzq_inj {i j i' j' : Fin N} {x y x' y' : Fin n} {hxy : x ≠ y} {hxy' : x' ≠ y'}
    (h : wzq i j x y hxy = wzq i' j' x' y' hxy') : i = i' ∧ j = j' ∧ x = x' ∧ y = y' := by
  have hv := congrArg Subtype.val h
  simp only [wzq, quartetTree_val] at hv
  rcases Finset.pair_eq_pair_iff.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases Finset.pair_eq_pair_iff.1 h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases Finset.pair_eq_pair_iff.1 h2 with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · simp only [Sum.inl.injEq, Sum.inr.injEq] at e1 e2 e3 e4
        exact ⟨e1, e4, e2, e3⟩
      · simp at e3
    · simp at e1
  · rcases Finset.pair_eq_pair_iff.1 h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp at e1

/-- `Rel M i j x y`: the tree `M` displays the quartet tree `wx|yz` of the leaf `i` of `W`, the
leaf `j` of `Z` and the elements `x`, `y`. -/
def Rel (M : Finset (Finset (Leaf n N))) (i j : Fin N) (x y : Fin n) : Prop :=
  ∃ h : x ≠ y, Displays M (wzq i j x y h)

/-- An augmented caterpillar displays `wx|yz` exactly when `x` comes before `y`. -/
theorem rel_tree_iff (pos : Fin n → ℕ) (i j : Fin N) (x y : Fin n) :
    Rel (tree pos) i j x y ↔ pos x < pos y := by
  constructor
  · rintro ⟨h, hd⟩
    exact (displays_wzq_iff i j h).1 hd
  · intro hlt
    have h : x ≠ y := fun e => by
      subst e
      exact lt_irrefl _ hlt
    exact ⟨h, (displays_wzq_iff i j h).2 hlt⟩

/-! ### The quartet trees with two leaves of `W` or of `Z` -/

/-- The number of quartet trees with two leaves of `W` or of `Z` that an augmented caterpillar
displays: the same for all of them (`displays_tree_of_two_le`). -/
def bCount (n N : ℕ) : ℕ :=
  #(univ.filter fun s : QuartetTree (Leaf n N) => Displays (tree fun x : Fin n => (x : ℕ)) s ∧ IsB s)

theorem card_B_le {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) (M : Finset (Finset (Leaf n N)))
    (g : Fin m × Fin 3 × Bool) :
    #(univ.filter fun s => (Displays M s ∧ Displays (geneTree (N := N) C g) s) ∧ IsB s) ≤
      bCount n N := by
  refine card_le_card fun s hs => ?_
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  exact ⟨displays_tree_of_two_le hs.2 hs.1.2, hs.2⟩

theorem card_B_tree {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) (pos : Fin n → ℕ)
    (g : Fin m × Fin 3 × Bool) :
    #(univ.filter fun s => (Displays (tree pos) s ∧ Displays (geneTree (N := N) C g) s) ∧ IsB s) =
      bCount n N := by
  unfold bCount geneTree
  congr 1
  refine filter_congr fun s _ => ⟨fun h => ⟨displays_tree_of_two_le h.2 h.1.1, h.2⟩,
    fun h => ⟨⟨displays_tree_of_two_le h.2 h.1, displays_tree_of_two_le h.2 h.1⟩, h.2⟩⟩

/-! ### The quartet trees with at most one leaf of `W` and `Z` -/

/-- The leaves of the elements. -/
def spSet : Finset (Leaf n N) := univ.image sp

theorem card_spSet : #(spSet : Finset (Leaf n N)) = n := by
  rw [spSet, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]

theorem card_wSet_union_zSet : #(wSet ∪ zSet : Finset (Leaf n N)) ≤ 2 * N := by
  refine (card_union_le _ _).trans ?_
  have h1 : #(wSet : Finset (Leaf n N)) ≤ N := card_image_le.trans (by simp)
  have h2 : #(zSet : Finset (Leaf n N)) ≤ N := card_image_le.trans (by simp)
  omega

theorem mem_spSet_of_notMem {b : Leaf n N} (hw : b ∉ wSet) (hz : b ∉ zSet) : b ∈ spSet := by
  rcases b with x | i | j
  · simp [spSet]
  · exact absurd (wl_mem_wSet i) hw
  · exact absurd (zl_mem_zSet j) hz

/-- The sets of four leaves with at most one leaf of `W` and `Z` together: at most `n⁴ + 2Nn³`. -/
theorem card_fourSets_R :
    #(univ.filter fun q : Finset (Leaf n N) => #q = 4 ∧ #(q ∩ wSet) + #(q ∩ zSet) ≤ 1) ≤
      n ^ 4 + 2 * N * n ^ 3 := by
  have hsub : univ.filter (fun q : Finset (Leaf n N) => #q = 4 ∧ #(q ∩ wSet) + #(q ∩ zSet) ≤ 1) ⊆
      powersetCard 4 spSet ∪ (wSet ∪ zSet).biUnion fun a => (powersetCard 3 spSet).image (insert a) := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    obtain ⟨h4, h1⟩ := hq
    have hWZ : #(q ∩ (wSet ∪ zSet)) ≤ 1 := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hWZ with h0 | h1'
    · refine mem_union_left _ (mem_powersetCard.2 ⟨fun b hb => ?_, h4⟩)
      have : b ∉ wSet ∪ zSet := fun hb' =>
        (card_pos.2 ⟨b, mem_inter.2 ⟨hb, hb'⟩⟩).ne' h0
      rw [mem_union, not_or] at this
      exact mem_spSet_of_notMem this.1 this.2
    · obtain ⟨a, ha⟩ := card_eq_one.1 h1'
      have haq : a ∈ q ∩ (wSet ∪ zSet) := ha ▸ mem_singleton_self a
      refine mem_union_right _ (mem_biUnion.2 ⟨a, (mem_inter.1 haq).2, mem_image.2
        ⟨q.erase a, mem_powersetCard.2 ⟨fun b hb => ?_, ?_⟩, insert_erase (mem_inter.1 haq).1⟩⟩)
      · obtain ⟨hba, hb⟩ := mem_erase.1 hb
        have : b ∉ wSet ∪ zSet := fun hb' => hba (by
          have : b ∈ q ∩ (wSet ∪ zSet) := mem_inter.2 ⟨hb, hb'⟩
          rw [ha] at this
          exact mem_singleton.1 this)
        rw [mem_union, not_or] at this
        exact mem_spSet_of_notMem this.1 this.2
      · rw [card_erase_of_mem (mem_inter.1 haq).1, h4]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_powersetCard, card_spSet]
  have hb : #((wSet ∪ zSet : Finset (Leaf n N)).biUnion fun a =>
      (powersetCard 3 spSet).image (insert a)) ≤ 2 * N * n.choose 3 := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun a _ => card_image_le).trans ?_
    rw [sum_const, card_powersetCard, card_spSet, smul_eq_mul]
    exact Nat.mul_le_mul_right _ card_wSet_union_zSet
  have h4 := Nat.choose_le_pow n 4
  have h3 := Nat.choose_le_pow n 3
  have : 2 * N * n.choose 3 ≤ 2 * N * n ^ 3 := Nat.mul_le_mul_left _ h3
  omega

/-- A tree displays at most `n⁴ + 2Nn³` quartet trees with at most one leaf of `W` and `Z`
together. -/
theorem card_R_le (M : Finset (Finset (Leaf n N))) {T : Finset (Finset (Leaf n N))}
    (hT : IsUnrootedTree T) :
    #(univ.filter fun s => (Displays M s ∧ Displays T s) ∧ IsR s) ≤ n ^ 4 + 2 * N * n ^ 3 := by
  have h1 : #(univ.filter fun s => (Displays M s ∧ Displays T s) ∧ IsR s) ≤
      #(univ.filter fun s : QuartetTree (Leaf n N) => Displays T s ∧ IsR s) :=
    card_le_card fun s hs => by
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact ⟨hs.1.2, hs.2⟩
  have h2 : #(univ.filter fun s : QuartetTree (Leaf n N) => Displays T s ∧ IsR s) ≤
      #(univ.filter fun q : Finset (Leaf n N) => #q = 4 ∧ #(q ∩ wSet) + #(q ∩ zSet) ≤ 1) := by
    refine card_le_card_of_injOn QuartetTree.taxa (fun s hs => ?_) (fun s hs s' hs' h => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      exact ⟨s.card_taxa, hs.2⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
      exact hT.displays_unique hs.1 hs'.1 h
  exact h1.trans (h2.trans card_fourSets_R)

/-! ### The quartet trees with one leaf of `W` and one of `Z` -/

/-- The quartet trees with one leaf of `W` and one of `Z` that a tree `M` and an augmented
caterpillar both display: for each leaf `i` of `W` and `j` of `Z`, the pairs `x, y` of elements
with `x` before `y` in the caterpillar and `wx|yz` displayed by `M`. -/
theorem card_WZ_eq (M : Finset (Finset (Leaf n N))) (pos : Fin n → ℕ) :
    #(univ.filter fun s => (Displays M s ∧ Displays (tree pos) s) ∧ IsWZ s) =
      ∑ i, ∑ j, #(univ.filter fun p : Fin n × Fin n => pos p.1 < pos p.2 ∧ Rel M i j p.1 p.2) := by
  have hne : ∀ {x y : Fin n}, pos x < pos y → x ≠ y := fun hlt e => by
    subst e
    exact lt_irrefl _ hlt
  have hbij : #(univ.filter fun s => (Displays M s ∧ Displays (tree pos) s) ∧ IsWZ s) =
      #(univ.filter fun q : Fin N × Fin N × Fin n × Fin n =>
        pos q.2.2.1 < pos q.2.2.2 ∧ Rel M q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    symm
    refine card_bij (fun q hq => wzq q.1 q.2.1 q.2.2.1 q.2.2.2 (hne (mem_filter.1 hq).2.1))
      (fun q hq => ?_) (fun q hq q' hq' h => ?_) (fun s hs => ?_)
    · obtain ⟨-, hlt, h, hd⟩ := mem_filter.1 hq
      refine mem_filter.2 ⟨mem_univ _, ⟨hd, (displays_wzq_iff _ _ _).2 hlt⟩, isWZ_wzq _ _ _⟩
    · obtain ⟨e1, e2, e3, e4⟩ := wzq_inj h
      obtain ⟨i, j, x, y⟩ := q
      obtain ⟨i', j', x', y'⟩ := q'
      simp only at e1 e2 e3 e4
      subst e1 e2 e3 e4
      rfl
    · obtain ⟨-, ⟨hdM, hdT⟩, hw, hz⟩ := mem_filter.1 hs
      obtain ⟨i, j, x, y, hxy, hlt, rfl⟩ := eq_wzq_of_displays hw hz hdT
      exact ⟨(i, j, x, y), mem_filter.2 ⟨mem_univ _, hlt, hxy, hdM⟩, rfl⟩
  rw [hbij, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

/-! ### The pairs of elements in the two caterpillars of a pair -/

theorem fwd_lt_iff_of_ne {u v x y : Fin n} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    fwd u v x < fwd u v y ↔ x < y := by
  simp only [fwd, hxu, hxv, hyu, hyv, ite_false, Fin.lt_def]
  omega

theorem bwd_lt_iff_of_ne {u v x y : Fin n} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    bwd u v x < bwd u v y ↔ y < x := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [bwd, hxu, hxv, hyu, hyv, ite_false, Fin.lt_def]
  omega

/-- In the two caterpillars of the pair `u < v`, the pair `u, v` is in order in both, the pair
`v, u` in neither, and every other pair of distinct elements in exactly one. -/
theorem fwd_bwd_count {u v x y : Fin n} (huv : u ≠ v) (hxy : x ≠ y) :
    (if fwd u v x < fwd u v y then 1 else 0) + (if bwd u v x < bwd u v y then 1 else 0) =
      if x = u ∧ y = v then 2 else if x = v ∧ y = u then 0 else 1 := by
  have hx := x.isLt
  have hy := y.isLt
  have huv' : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
  have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  unfold fwd bwd
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- In the two caterpillars of the pair `u < v`, a pair `x, y` other than `u, v` is in order in exactly
one of them, and `u, v` in both. -/
theorem fwd_add_bwd (R : Fin n → Fin n → Prop) {u v : Fin n} (huv : u ≠ v) (hirr : ∀ x, ¬ R x x) :
    #(univ.filter fun p : Fin n × Fin n => fwd u v p.1 < fwd u v p.2 ∧ R p.1 p.2) +
      #(univ.filter fun p : Fin n × Fin n => bwd u v p.1 < bwd u v p.2 ∧ R p.1 p.2) =
    #(univ.filter fun p : Fin n × Fin n => R p.1 p.2 ∧ p ≠ (u, v) ∧ p ≠ (v, u)) +
      2 * (if R u v then 1 else 0) := by
  have hu : ∑ p : Fin n × Fin n, (if p = (u, v) then (if R u v then 2 else 0) else 0) =
      2 * (if R u v then 1 else 0) := by
    rw [sum_ite_eq' univ (u, v), ite_eq_left (mem_univ _)]
    split_ifs <;> rfl
  rw [card_filter, card_filter, card_filter, ← hu, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨x, y⟩ := p
  by_cases hR : R x y
  · have hxy : x ≠ y := fun e => hirr x (e ▸ hR)
    have hc := fwd_bwd_count huv hxy
    have e1 : (if fwd u v x < fwd u v y ∧ R x y then 1 else 0) =
        (if fwd u v x < fwd u v y then 1 else 0) := by simp only [hR, and_true]
    have e2 : (if bwd u v x < bwd u v y ∧ R x y then 1 else 0) =
        (if bwd u v x < bwd u v y then 1 else 0) := by simp only [hR, and_true]
    rw [e1, e2, hc]
    by_cases h1 : x = u ∧ y = v
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hR]
    · by_cases h2 : x = v ∧ y = u
      · obtain ⟨rfl, rfl⟩ := h2
        simp [huv, huv.symm]
      · have h1' : (x, y) ≠ (u, v) := fun e => h1 (Prod.mk.inj e)
        have h2' : (x, y) ≠ (v, u) := fun e => h2 (Prod.mk.inj e)
        simp [h1, h2, h1', h2', hR]
  · have e : (if (x, y) = (u, v) then (if R u v then 2 else 0) else 0) = 0 := by
      split_ifs with h h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact absurd h' hR
      · rfl
      · rfl
    rw [e]
    simp [hR]

/-- The pairs other than `u, v` related by an asymmetric relation: at most `C(n, 2) - 1`. With
`fwd_add_bwd`, this is the source's Lemma 2 for one leaf of `W` and one of `Z`: a tree displays at
most half of the out-quartets of a pair of gene trees. -/
theorem card_asymm_le (R : Fin n → Fin n → Prop) (hasymm : ∀ x y, R x y → ¬ R y x) {u v : Fin n}
    (huv : u ≠ v) :
    #(univ.filter fun p : Fin n × Fin n => R p.1 p.2 ∧ p ≠ (u, v) ∧ p ≠ (v, u)) ≤
      n.choose 2 - 1 := by
  have hcard : #((powersetCard 2 (univ : Finset (Fin n))).erase {u, v}) = n.choose 2 - 1 := by
    rw [card_erase_of_mem (mem_powersetCard.2 ⟨subset_univ _, card_pair huv⟩), card_powersetCard,
      card_univ, Fintype.card_fin]
  rw [← hcard]
  refine card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset (Fin n))) (fun p hp => ?_)
    (fun p hp p' hp' h => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨hR, h1, h2⟩ := hp
    have hne : p.1 ≠ p.2 := fun e => hasymm _ _ hR (e ▸ e ▸ hR)
    refine mem_coe.2 (mem_erase.2 ⟨fun e => ?_, mem_powersetCard.2 ⟨subset_univ _, card_pair hne⟩⟩)
    rcases Finset.pair_eq_pair_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact h1 (Prod.ext e1 e2)
    · exact h2 (Prod.ext e1 e2)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
    rcases Finset.pair_eq_pair_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext e1 e2
    · exfalso
      have := hp'.1
      rw [← e1, ← e2] at this
      exact hasymm _ _ hp.1 this

/-- The pairs other than `u, v` in order in a linear ordering: exactly `C(n, 2) - 1`, the second
part of the source's Lemma 2. -/
theorem card_lt_eq {pos : Fin n → ℕ} (hpos : Function.Injective pos) {u v : Fin n} (huv : u ≠ v) :
    #(univ.filter fun p : Fin n × Fin n => pos p.1 < pos p.2 ∧ p ≠ (u, v) ∧ p ≠ (v, u)) =
      n.choose 2 - 1 := by
  refine le_antisymm ?_ ?_
  · convert card_asymm_le (fun x y => pos x < pos y) (fun x y h h' => by omega) huv using 2
    congr
  have hcard : #((powersetCard 2 (univ : Finset (Fin n))).erase {u, v}) = n.choose 2 - 1 := by
    rw [card_erase_of_mem (mem_powersetCard.2 ⟨subset_univ _, card_pair huv⟩), card_powersetCard,
      card_univ, Fintype.card_fin]
  rw [← hcard]
  -- each pair `{a, b}` is `(a, b)` or `(b, a)` in order
  refine card_le_card_of_surjOn (fun p => ({p.1, p.2} : Finset (Fin n))) ?_
  intro A hA
  obtain ⟨hAuv, hA2⟩ := mem_erase.1 (mem_coe.1 hA)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hA2).2
  have hpab : pos a ≠ pos b := fun e => hab (hpos e)
  rcases lt_or_gt_of_ne hpab with h | h
  · refine ⟨(a, b), ?_, rfl⟩
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq]
    refine ⟨h, fun e => hAuv (by rw [e.1, e.2]), fun e => hAuv (by rw [e.1, e.2, pair_comm])⟩
  · refine ⟨(b, a), ?_, by simp only; exact pair_comm b a⟩
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq]
    refine ⟨h, fun e => hAuv (by rw [e.1, e.2, pair_comm]), fun e => hAuv (by rw [e.1, e.2])⟩

end External.LafondScornavacca2019
