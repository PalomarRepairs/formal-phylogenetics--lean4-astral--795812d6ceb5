module

public import Astral.Approach.Tripartitions

/-!
# Computing the weight of a tripartition from the gene trees

Mirarab et al. 2014, Section 2 ("we just need to find the intersection of clusters of the
tripartition and all the tripartitions from all gene trees"), and its supplement, Section 1
("Preprocessing"). For two tripartitions `M = (A₁|A₂|A₃)` and `M' = (B₁|B₂|B₃)` with
`nᵢⱼ = |Aᵢ ∩ Bⱼ|`,

`QI(M, M') = F(n₁₁, n₂₂, n₃₃) + F(n₁₁, n₂₃, n₃₂) + F(n₁₂, n₂₁, n₃₃) + F(n₁₂, n₂₃, n₃₁)
  + F(n₁₃, n₂₁, n₃₂) + F(n₁₃, n₂₂, n₃₁)`,

and the weight of a tripartition `N` is `W(N) = ∑_{g ∈ G} ∑_{M ∈ Tri(g)} QI(N, M)`.

The supplement describes `QI(M, M')` as "the number of quartet trees that map to both tripartitions
`M` and `M'`". The formula counts the quartet trees that map to both with the same cherry inside a
part of each (`qi_eq_card`): those mapped to both with different cherries inside the parts are left
out (`qi_ne_card_anchoredAt_both`). With the formula, `W(N)` counts each quartet tree of each gene
tree once (`supp_W`); with the description, each would count twice.

## Conventions

* `QI` takes the parts of `M` and `M'` in order, as the supplement writes it. At a node of a gene
  tree, whose parts are unordered, `qiNode` sums over the six ways to number them
  (`orderings`); it is `QI` for any numbering (`qiNode_eq_QI`).
* The proof of `supp_W` sorts the quartet trees associated with `N` and induced by a gene tree by the
  cells `Aᵢ ∩ Bⱼ` that hold their species: those of each numbering of a node `M` are counted by
  `F` on the sizes of the cells (`card_filter_cellAnchored`), and by Lemma 1 each quartet tree
  falls at exactly one node.
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics Phylogenetics.TreeMetric
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `QI(M, M')` for `M = (A₁|A₂|A₃)` and `M' = (B₁|B₂|B₃)`, as the supplement writes it, with
`nᵢⱼ = |Aᵢ ∩ Bⱼ|`. -/
def QI (A₁ A₂ A₃ B₁ B₂ B₃ : Finset X) : ℕ :=
  F #(A₁ ∩ B₁) #(A₂ ∩ B₂) #(A₃ ∩ B₃) + F #(A₁ ∩ B₁) #(A₂ ∩ B₃) #(A₃ ∩ B₂) +
    F #(A₁ ∩ B₂) #(A₂ ∩ B₁) #(A₃ ∩ B₃) + F #(A₁ ∩ B₂) #(A₂ ∩ B₃) #(A₃ ∩ B₁) +
    F #(A₁ ∩ B₃) #(A₂ ∩ B₁) #(A₃ ∩ B₂) + F #(A₁ ∩ B₃) #(A₂ ∩ B₂) #(A₃ ∩ B₁)

/-- The ways to number the parts of a node `P`: the triples of distinct blocks of `P`. -/
def orderings (P : Finset (Finset X)) : Finset (Finset X × Finset X × Finset X) :=
  (P ×ˢ P ×ˢ P).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- `QI(N, M)` for a tripartition `N = (A₁|A₂|A₃)` and a node `M` of a gene tree, given by its
partition `P`: the sum over the ways to number the parts of `M`. -/
def qiNode (A₁ A₂ A₃ : Finset X) (P : Finset (Finset X)) : ℕ :=
  ∑ t ∈ orderings P, F #(A₁ ∩ t.1) #(A₂ ∩ t.2.1) #(A₃ ∩ t.2.2)

omit [Fintype X] in
/-- A node with three distinct parts has six numberings. -/
theorem orderings_three {B₁ B₂ B₃ : Finset X} (h₁₂ : B₁ ≠ B₂) (h₁₃ : B₁ ≠ B₃) (h₂₃ : B₂ ≠ B₃) :
    orderings {B₁, B₂, B₃} = {(B₁, B₂, B₃), (B₁, B₃, B₂), (B₂, B₁, B₃), (B₂, B₃, B₁),
      (B₃, B₁, B₂), (B₃, B₂, B₁)} := by
  ext ⟨a, b, c⟩
  simp only [orderings, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
  have := h₁₂.symm
  have := h₁₃.symm
  have := h₂₃.symm
  constructor
  · rintro ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> simp_all
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp_all

omit [Fintype X] in
/-- At a node with three distinct sides `B₁`, `B₂`, `B₃`, `qiNode` is the supplement's `QI`, for any
numbering of the sides. -/
theorem qiNode_eq_QI (A₁ A₂ A₃ : Finset X) {B₁ B₂ B₃ : Finset X} (h₁₂ : B₁ ≠ B₂) (h₁₃ : B₁ ≠ B₃)
    (h₂₃ : B₂ ≠ B₃) : qiNode A₁ A₂ A₃ {B₁, B₂, B₃} = QI A₁ A₂ A₃ B₁ B₂ B₃ := by
  have := h₁₂.symm
  have := h₁₃.symm
  have := h₂₃.symm
  rw [qiNode, orderings_three h₁₂ h₁₃ h₂₃, sum_insert (by simp_all), sum_insert (by simp_all),
    sum_insert (by simp_all), sum_insert (by simp_all), sum_insert (by simp_all), sum_singleton]
  unfold QI
  ring

/-- The quartet tree `s` is associated with the tripartition `(A₁|A₂|A₃)`, with its cherry `Q`
inside one of the parts. -/
def IsAnchoredWith (A₁ A₂ A₃ : Finset X) (Q : Finset X) (s : QuartetTree X) : Prop :=
  Q ∈ s.val ∧ IsAnchoredAt A₁ A₂ A₃ s ∧ (Q ⊆ A₁ ∨ Q ⊆ A₂ ∨ Q ⊆ A₃)

omit [Fintype X] in
/-- A cherry inside the third part and the two other parts meeting the quartet tree: the other
cherry is split between them. -/
theorem isSplitBy_of_subset {D₁ D₂ D₃ : Finset X} (h₁₂ : Disjoint D₁ D₂) (h₁₃ : Disjoint D₁ D₃)
    (h₂₃ : Disjoint D₂ D₃) {s : QuartetTree X} {Q : Finset X} (hQ : Q ∈ s.val) (hQ₃ : Q ⊆ D₃)
    (h₁ : (s.taxa ∩ D₁).Nonempty) (h₂ : (s.taxa ∩ D₂).Nonempty) : IsSplitBy D₁ D₂ D₃ s := by
  obtain ⟨z, hz⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  have hR := s.sdiff_mem hQ
  have hzR : z ∈ s.taxa \ Q :=
    mem_sdiff.2 ⟨(mem_inter.1 hz).1, fun h => disjoint_left.1 h₁₃ (mem_inter.1 hz).2 (hQ₃ h)⟩
  have hwR : w ∈ s.taxa \ Q :=
    mem_sdiff.2 ⟨(mem_inter.1 hw).1, fun h => disjoint_left.1 h₂₃ (mem_inter.1 hw).2 (hQ₃ h)⟩
  have hzw : z ≠ w := fun h => disjoint_left.1 h₁₂ (mem_inter.1 hz).2 (h ▸ (mem_inter.1 hw).2)
  have hReq : s.taxa \ Q = {z, w} :=
    (eq_of_subset_of_card_le (by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hzR
      · rw [mem_singleton.1 hx]
        exact hwR) (by rw [s.card_of_mem hR, card_pair hzw])).symm
  refine ⟨z, (mem_inter.1 hz).2, w, (mem_inter.1 hw).2, hReq ▸ hR, ?_⟩
  rw [← hReq, sdiff_sdiff_right_self, inter_eq_right.2 (s.subset_taxa hQ)]
  exact hQ₃

omit [Fintype X] in
/-- A quartet tree with a cherry split between `E₁` and `E₂` and the other inside `E₃`: its species
lie in the three parts, each part meets them, and a cherry lies inside `E₃`. -/
theorem IsSplitBy.cover {E₁ E₂ E₃ : Finset X} {s : QuartetTree X} (h : IsSplitBy E₁ E₂ E₃ s) :
    s.taxa ⊆ E₁ ∪ E₂ ∪ E₃ ∧ (s.taxa ∩ E₁).Nonempty ∧ (s.taxa ∩ E₂).Nonempty ∧
      (s.taxa ∩ E₃).Nonempty ∧ ∃ Q ∈ s.val, Q ⊆ E₃ := by
  obtain ⟨a, ha, b, hb, hab, hsub⟩ := h
  have hR := s.sdiff_mem hab
  obtain ⟨z, hz⟩ : (s.taxa \ {a, b}).Nonempty := by
    rw [← card_pos, s.card_of_mem hR]
    norm_num
  refine ⟨fun x hx => ?_, ⟨a, mem_inter.2 ⟨s.subset_taxa hab (by simp), ha⟩⟩,
    ⟨b, mem_inter.2 ⟨s.subset_taxa hab (by simp), hb⟩⟩, ⟨z, mem_inter.2 ⟨(mem_sdiff.1 hz).1, hsub hz⟩⟩,
    _, hR, hsub⟩
  by_cases hx' : x ∈ ({a, b} : Finset X)
  · rcases mem_insert.1 hx' with rfl | hx'
    · exact mem_union_left _ (mem_union_left _ ha)
    · rw [mem_singleton.1 hx']
      exact mem_union_left _ (mem_union_right _ hb)
  · exact mem_union_right _ (hsub (mem_sdiff.2 ⟨hx, hx'⟩))

omit [Fintype X] in
/-- **Association, by the parts that the species meet.** For three pairwise disjoint parts, a
quartet tree is associated with `(D₁|D₂|D₃)` exactly when its species lie in the parts, each part
meets them, and one of its cherries lies inside a part. -/
theorem isAnchoredAt_iff {D₁ D₂ D₃ : Finset X} (h₁₂ : Disjoint D₁ D₂) (h₁₃ : Disjoint D₁ D₃)
    (h₂₃ : Disjoint D₂ D₃) (s : QuartetTree X) :
    IsAnchoredAt D₁ D₂ D₃ s ↔ s.taxa ⊆ D₁ ∪ D₂ ∪ D₃ ∧ (s.taxa ∩ D₁).Nonempty ∧
      (s.taxa ∩ D₂).Nonempty ∧ (s.taxa ∩ D₃).Nonempty ∧
      ∃ Q ∈ s.val, Q ⊆ D₁ ∨ Q ⊆ D₂ ∨ Q ⊆ D₃ := by
  constructor
  · rintro (h | h | h)
    · obtain ⟨hc, h₁, h₂, h₃, Q, hQ, hQs⟩ := IsSplitBy.cover h
      exact ⟨hc, h₁, h₂, h₃, Q, hQ, Or.inr (Or.inr hQs)⟩
    · obtain ⟨hc, h₂, h₃, h₁, Q, hQ, hQs⟩ := IsSplitBy.cover h
      refine ⟨fun x hx => ?_, h₁, h₂, h₃, Q, hQ, Or.inl hQs⟩
      have := hc hx
      simp only [mem_union] at this ⊢
      tauto
    · obtain ⟨hc, h₃, h₁, h₂, Q, hQ, hQs⟩ := IsSplitBy.cover h
      refine ⟨fun x hx => ?_, h₁, h₂, h₃, Q, hQ, Or.inr (Or.inl hQs)⟩
      have := hc hx
      simp only [mem_union] at this ⊢
      tauto
  · rintro ⟨-, h₁, h₂, h₃, Q, hQ, hQ₁ | hQ₂ | hQ₃⟩
    · exact Or.inr (Or.inl (isSplitBy_of_subset h₂₃ h₁₂.symm h₁₃.symm hQ hQ₁ h₂ h₃))
    · exact Or.inr (Or.inr (isSplitBy_of_subset h₁₃.symm h₂₃.symm h₁₂ hQ hQ₂ h₃ h₁))
    · exact Or.inl (isSplitBy_of_subset h₁₂ h₁₃ h₂₃ hQ hQ₃ h₁ h₂)

/-- The quartet tree `s` is associated with the cells `Aₖ ∩ tₖ` of the tripartition `(A₁|A₂|A₃)` and
of a numbering `t` of the parts of a node. -/
def CellAnchored (A₁ A₂ A₃ : Finset X) (t : Finset X × Finset X × Finset X) (s : QuartetTree X) :
    Prop :=
  IsAnchoredAt (A₁ ∩ t.1) (A₂ ∩ t.2.1) (A₃ ∩ t.2.2) s

omit [Fintype X] in
/-- The cells of a quartet tree determine the numbering. -/
theorem eq_of_cellAnchored {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃)
    (h₂₃ : Disjoint A₂ A₃) {P : Finset (Finset X)} (hP : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C)
    {t t' : Finset X × Finset X × Finset X} (ht : t ∈ orderings P) (ht' : t' ∈ orderings P)
    {s : QuartetTree X} (h : CellAnchored A₁ A₂ A₃ t s) (h' : CellAnchored A₁ A₂ A₃ t' s) :
    t = t' := by
  simp only [orderings, mem_filter, mem_product] at ht ht'
  obtain ⟨⟨ht1, ht2, ht3⟩, -⟩ := ht
  obtain ⟨⟨ht1', ht2', ht3'⟩, -⟩ := ht'
  have d1 : ∀ {B C : Finset X}, Disjoint (A₁ ∩ B) (A₂ ∩ C) := fun {_ _} =>
    h₁₂.mono inter_subset_left inter_subset_left
  have d2 : ∀ {B C : Finset X}, Disjoint (A₁ ∩ B) (A₃ ∩ C) := fun {_ _} =>
    h₁₃.mono inter_subset_left inter_subset_left
  have d3 : ∀ {B C : Finset X}, Disjoint (A₂ ∩ B) (A₃ ∩ C) := fun {_ _} =>
    h₂₃.mono inter_subset_left inter_subset_left
  obtain ⟨-, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, ⟨z₃, hz₃⟩, -⟩ := (isAnchoredAt_iff d1 d2 d3 s).1 h
  obtain ⟨hc', -⟩ := (isAnchoredAt_iff d1 d2 d3 s).1 h'
  -- each `zₖ` lies in the `k`-th cell of `t'` as well
  have key : ∀ {B B' : Finset X} {z : X}, B ∈ P → B' ∈ P → z ∈ B → z ∈ B' → B = B' :=
    fun hB hB' hz hz' => by
      by_contra hne
      exact disjoint_left.1 (hP _ hB _ hB' hne) hz hz'
  have m₁ := hc' (mem_inter.1 hz₁).1
  have m₂ := hc' (mem_inter.1 hz₂).1
  have m₃ := hc' (mem_inter.1 hz₃).1
  have a₁ := (mem_inter.1 (mem_inter.1 hz₁).2)
  have a₂ := (mem_inter.1 (mem_inter.1 hz₂).2)
  have a₃ := (mem_inter.1 (mem_inter.1 hz₃).2)
  simp only [mem_union, mem_inter] at m₁ m₂ m₃
  have e₁ : t.1 = t'.1 := by
    rcases m₁ with (h | h) | h
    · exact key ht1 ht1' a₁.2 h.2
    · exact absurd h.1 (disjoint_left.1 h₁₂ a₁.1)
    · exact absurd h.1 (disjoint_left.1 h₁₃ a₁.1)
  have e₂ : t.2.1 = t'.2.1 := by
    rcases m₂ with (h | h) | h
    · exact absurd a₂.1 (disjoint_left.1 h₁₂ h.1)
    · exact key ht2 ht2' a₂.2 h.2
    · exact absurd h.1 (disjoint_left.1 h₂₃ a₂.1)
  have e₃ : t.2.2 = t'.2.2 := by
    rcases m₃ with (h | h) | h
    · exact absurd a₃.1 (disjoint_left.1 h₁₃ h.1)
    · exact absurd a₃.1 (disjoint_left.1 h₂₃ h.1)
    · exact key ht3 ht3' a₃.2 h.2
  exact Prod.ext e₁ (Prod.ext e₂ e₃)

/-- **The quartet trees counted by `qiNode`.** For a partition `(A₁|A₂|A₃)` and a node with pairwise
disjoint parts, `qiNode` counts the quartet trees associated with the cells of some numbering of
the parts of the node. -/
theorem card_filter_cellAnchored {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂)
    (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) {P : Finset (Finset X)}
    (hP : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) :
    #(univ.filter fun s => ∃ t ∈ orderings P, CellAnchored A₁ A₂ A₃ t s) = qiNode A₁ A₂ A₃ P := by
  have hU : univ.filter (fun s => ∃ t ∈ orderings P, CellAnchored A₁ A₂ A₃ t s) =
      (orderings P).biUnion fun t => univ.filter fun s => CellAnchored A₁ A₂ A₃ t s := by
    ext s
    simp
  rw [hU, card_biUnion]
  · refine sum_congr rfl fun t _ => ?_
    exact card_filter_isAnchoredAt (h₁₂.mono inter_subset_left inter_subset_left)
      (h₁₃.mono inter_subset_left inter_subset_left) (h₂₃.mono inter_subset_left inter_subset_left)
  · intro t ht t' ht' hne
    exact disjoint_filter.2 fun s _ h h' =>
      hne (eq_of_cellAnchored h₁₂ h₁₃ h₂₃ hP ht ht' h h')

/-- Two species lie in the same part of `(D₁|D₂|D₃)`. -/
def SamePart (D₁ D₂ D₃ : Finset X) (x y : X) : Prop :=
  (x ∈ D₁ ∧ y ∈ D₁) ∨ (x ∈ D₂ ∧ y ∈ D₂) ∨ (x ∈ D₃ ∧ y ∈ D₃)

omit [Fintype X] in
/-- For a quartet tree associated with `(D₁|D₂|D₃)` with its cherry `Q` inside a part, two of its
species lie in the same part exactly when they are equal or both in `Q`. -/
theorem IsAnchoredWith.samePart_iff {D₁ D₂ D₃ : Finset X} (h₁₂ : Disjoint D₁ D₂)
    (h₁₃ : Disjoint D₁ D₃) (h₂₃ : Disjoint D₂ D₃) {Q : Finset X} {s : QuartetTree X}
    (h : IsAnchoredWith D₁ D₂ D₃ Q s) {x y : X} (hx : x ∈ s.taxa) (hy : y ∈ s.taxa) :
    SamePart D₁ D₂ D₃ x y ↔ x = y ∨ (x ∈ Q ∧ y ∈ Q) := by
  obtain ⟨hQ, ha, hQp⟩ := h
  obtain ⟨hc, h₁, h₂, h₃, -⟩ := (isAnchoredAt_iff h₁₂ h₁₃ h₂₃ s).1 ha
  -- the general case: `Q` inside `E₃`, and the two other parts meet the other cherry in one
  -- species each
  have gen : ∀ {E₁ E₂ E₃ : Finset X}, Disjoint E₁ E₂ → Disjoint E₁ E₃ → Disjoint E₂ E₃ →
      s.taxa ⊆ E₁ ∪ E₂ ∪ E₃ → (s.taxa ∩ E₁).Nonempty → (s.taxa ∩ E₂).Nonempty → Q ⊆ E₃ →
      ((x ∈ E₁ ∧ y ∈ E₁) ∨ (x ∈ E₂ ∧ y ∈ E₂) ∨ (x ∈ E₃ ∧ y ∈ E₃) ↔ x = y ∨ (x ∈ Q ∧ y ∈ Q)) := by
    intro E₁ E₂ E₃ d₁₂ d₁₃ d₂₃ hcov hE₁ hE₂ hQ₃
    have hR := s.sdiff_mem hQ
    obtain ⟨z, hz⟩ := hE₁
    obtain ⟨w, hw⟩ := hE₂
    have hzR : z ∈ s.taxa \ Q :=
      mem_sdiff.2 ⟨(mem_inter.1 hz).1, fun h => disjoint_left.1 d₁₃ (mem_inter.1 hz).2 (hQ₃ h)⟩
    have hwR : w ∈ s.taxa \ Q :=
      mem_sdiff.2 ⟨(mem_inter.1 hw).1, fun h => disjoint_left.1 d₂₃ (mem_inter.1 hw).2 (hQ₃ h)⟩
    have hzw : z ≠ w := fun h => disjoint_left.1 d₁₂ (mem_inter.1 hz).2 (h ▸ (mem_inter.1 hw).2)
    have hReq : s.taxa \ Q = {z, w} :=
      (eq_of_subset_of_card_le (by
        intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact hzR
        · rw [mem_singleton.1 hu]
          exact hwR) (by rw [s.card_of_mem hR, card_pair hzw])).symm
    -- every species is `z`, `w`, or in `Q`
    have hsp : ∀ u ∈ s.taxa, u = z ∨ u = w ∨ u ∈ Q := fun u hu => by
      by_cases huQ : u ∈ Q
      · exact Or.inr (Or.inr huQ)
      · have : u ∈ s.taxa \ Q := mem_sdiff.2 ⟨hu, huQ⟩
        rw [hReq] at this
        rcases mem_insert.1 this with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (mem_singleton.1 h))
    -- where each kind of species lies
    have hz₁ := (mem_inter.1 hz).2
    have hw₂ := (mem_inter.1 hw).2
    have hzQ : z ∉ Q := (mem_sdiff.1 hzR).2
    have hwQ : w ∉ Q := (mem_sdiff.1 hwR).2
    have loc : ∀ u ∈ s.taxa, (u ∈ E₁ ↔ u = z) ∧ (u ∈ E₂ ↔ u = w) ∧ (u ∈ E₃ ↔ u ∈ Q) := by
      intro u hu
      rcases hsp u hu with rfl | rfl | huQ
      · exact ⟨iff_of_true hz₁ rfl, iff_of_false (disjoint_left.1 d₁₂ hz₁) hzw,
          iff_of_false (disjoint_left.1 d₁₃ hz₁) hzQ⟩
      · exact ⟨iff_of_false (disjoint_right.1 d₁₂ hw₂) hzw.symm, iff_of_true hw₂ rfl,
          iff_of_false (disjoint_left.1 d₂₃ hw₂) hwQ⟩
      · have hu₃ := hQ₃ huQ
        exact ⟨iff_of_false (disjoint_right.1 d₁₃ hu₃) (fun h => hzQ (h ▸ huQ)),
          iff_of_false (disjoint_right.1 d₂₃ hu₃) (fun h => hwQ (h ▸ huQ)), iff_of_true hu₃ huQ⟩
    obtain ⟨hx₁, hx₂, hx₃⟩ := loc x hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := loc y hy
    rw [hx₁, hx₂, hx₃, hy₁, hy₂, hy₃]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · rcases hsp x hx with rfl | rfl | h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨h, h⟩)
      · exact Or.inr (Or.inr h)
  unfold SamePart
  rcases hQp with hQ₁ | hQ₂ | hQ₃
  · have := gen h₂₃ h₁₂.symm h₁₃.symm (fun u hu => by
      have := hc hu
      simp only [mem_union] at this ⊢
      tauto) h₂ h₃ hQ₁
    exact or_rotate.trans this
  · have := gen h₁₃.symm h₂₃.symm h₁₂ (fun u hu => by
      have := hc hu
      simp only [mem_union] at this ⊢
      tauto) h₃ h₁ hQ₂
    exact (or_rotate.trans or_rotate).trans this
  · exact gen h₁₂ h₁₃ h₂₃ hc h₁ h₂ hQ₃

omit [Fintype X] in
/-- The cherry of a quartet tree inside a part of a partition into three, with which the quartet tree
is associated, is unique. -/
theorem IsAnchoredWith.unique {D₁ D₂ D₃ : Finset X} (h₁₂ : Disjoint D₁ D₂) (h₁₃ : Disjoint D₁ D₃)
    (h₂₃ : Disjoint D₂ D₃) {Q Q' : Finset X} {s : QuartetTree X} (h : IsAnchoredWith D₁ D₂ D₃ Q s)
    (h' : IsAnchoredWith D₁ D₂ D₃ Q' s) : Q = Q' := by
  by_contra hne
  obtain ⟨y, hy⟩ : Q'.Nonempty := by
    rw [← card_pos, s.card_of_mem h'.1]
    norm_num
  obtain ⟨y', hy', hyy'⟩ : ∃ y' ∈ Q', y' ≠ y := by
    obtain ⟨u, v, huv, hQ'⟩ := card_eq_two.1 (s.card_of_mem h'.1)
    rw [hQ'] at hy ⊢
    rcases mem_insert.1 hy with rfl | hy
    · exact ⟨v, by simp, huv.symm⟩
    · rw [mem_singleton.1 hy]
      exact ⟨u, by simp, huv⟩
  have hdisj : Disjoint Q Q' := s.property.2.2 _ h.1 _ h'.1 hne
  have hyt := s.subset_taxa h'.1 hy
  have hy't := s.subset_taxa h'.1 hy'
  have h1 := (h'.samePart_iff h₁₂ h₁₃ h₂₃ hy't hyt).2 (Or.inr ⟨hy', hy⟩)
  rcases (h.samePart_iff h₁₂ h₁₃ h₂₃ hy't hyt).1 h1 with h2 | ⟨h2, -⟩
  · exact hyy' h2
  · exact disjoint_left.1 hdisj h2 hy'

omit [Fintype X] in
/-- The cells of a numbering of three parts of a node, with which a quartet tree is associated, give
its cherry inside a part of the tripartition and inside a part of the node. -/
theorem CellAnchored.isAnchoredWith {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂)
    (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) {t : Finset X × Finset X × Finset X}
    (hd₁₂ : Disjoint t.1 t.2.1) (hd₁₃ : Disjoint t.1 t.2.2) (hd₂₃ : Disjoint t.2.1 t.2.2)
    {s : QuartetTree X} (h : CellAnchored A₁ A₂ A₃ t s) :
    ∃ Q, IsAnchoredWith A₁ A₂ A₃ Q s ∧ IsAnchoredWith t.1 t.2.1 t.2.2 Q s := by
  have c₁₂ : Disjoint (A₁ ∩ t.1) (A₂ ∩ t.2.1) := h₁₂.mono inter_subset_left inter_subset_left
  have c₁₃ : Disjoint (A₁ ∩ t.1) (A₃ ∩ t.2.2) := h₁₃.mono inter_subset_left inter_subset_left
  have c₂₃ : Disjoint (A₂ ∩ t.2.1) (A₃ ∩ t.2.2) := h₂₃.mono inter_subset_left inter_subset_left
  obtain ⟨hc, n₁, n₂, n₃, Q, hQ, hQp⟩ := (isAnchoredAt_iff c₁₂ c₁₃ c₂₃ s).1 h
  have sub : ∀ {u : X}, u ∈ s.taxa → (u ∈ A₁ ∧ u ∈ t.1) ∨ (u ∈ A₂ ∧ u ∈ t.2.1) ∨
      (u ∈ A₃ ∧ u ∈ t.2.2) := fun hu => by
    have := hc hu
    simp only [mem_union, mem_inter] at this
    tauto
  have meet : ∀ {E F : Finset X}, (s.taxa ∩ (E ∩ F)).Nonempty → (s.taxa ∩ E).Nonempty ∧
      (s.taxa ∩ F).Nonempty := fun ⟨u, hu⟩ => by
    simp only [mem_inter] at hu
    exact ⟨⟨u, mem_inter.2 ⟨hu.1, hu.2.1⟩⟩, ⟨u, mem_inter.2 ⟨hu.1, hu.2.2⟩⟩⟩
  refine ⟨Q, ⟨hQ, (isAnchoredAt_iff h₁₂ h₁₃ h₂₃ s).2 ⟨fun u hu => ?_, (meet n₁).1, (meet n₂).1,
    (meet n₃).1, Q, hQ, ?_⟩, ?_⟩, ⟨hQ, (isAnchoredAt_iff hd₁₂ hd₁₃ hd₂₃ s).2 ⟨fun u hu => ?_,
    (meet n₁).2, (meet n₂).2, (meet n₃).2, Q, hQ, ?_⟩, ?_⟩⟩
  · rcases sub hu with h | h | h <;> simp [h]
  · rcases hQp with h | h | h
    · exact Or.inl (h.trans inter_subset_left)
    · exact Or.inr (Or.inl (h.trans inter_subset_left))
    · exact Or.inr (Or.inr (h.trans inter_subset_left))
  · rcases hQp with h | h | h
    · exact Or.inl (h.trans inter_subset_left)
    · exact Or.inr (Or.inl (h.trans inter_subset_left))
    · exact Or.inr (Or.inr (h.trans inter_subset_left))
  · rcases sub hu with h | h | h <;> simp [h]
  · rcases hQp with h | h | h
    · exact Or.inl (h.trans inter_subset_right)
    · exact Or.inr (Or.inl (h.trans inter_subset_right))
    · exact Or.inr (Or.inr (h.trans inter_subset_right))
  · rcases hQp with h | h | h
    · exact Or.inl (h.trans inter_subset_right)
    · exact Or.inr (Or.inl (h.trans inter_subset_right))
    · exact Or.inr (Or.inr (h.trans inter_subset_right))

omit [Fintype X] in
/-- A quartet tree associated with a partition `(A₁|A₂|A₃)` and with three distinct blocks
`B₁, B₂, B₃` of a node, with the same cherry inside a part of each, is associated with the cells of
a numbering of the blocks of the node. -/
theorem exists_cellAnchored {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃)
    (h₂₃ : Disjoint A₂ A₃) {P : Finset (Finset X)} {B₁ B₂ B₃ : Finset X} (hB₁ : B₁ ∈ P)
    (hB₂ : B₂ ∈ P) (hB₃ : B₃ ∈ P) (d₁₂ : Disjoint B₁ B₂) (d₁₃ : Disjoint B₁ B₃)
    (d₂₃ : Disjoint B₂ B₃) {Q : Finset X} {s : QuartetTree X} (hA : IsAnchoredWith A₁ A₂ A₃ Q s)
    (hB : IsAnchoredWith B₁ B₂ B₃ Q s) : ∃ t ∈ orderings P, CellAnchored A₁ A₂ A₃ t s := by
  obtain ⟨hcA, a₁, a₂, a₃, -⟩ := (isAnchoredAt_iff h₁₂ h₁₃ h₂₃ s).1 hA.2.1
  obtain ⟨hcB, -⟩ := (isAnchoredAt_iff d₁₂ d₁₃ d₂₃ s).1 hB.2.1
  let f : X → Finset X := fun u => if u ∈ B₁ then B₁ else if u ∈ B₂ then B₂ else B₃
  have hfmem : ∀ u ∈ s.taxa, u ∈ f u := fun u hu => by
    have := hcB hu
    simp only [f, mem_union] at this ⊢
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · tauto
  have hfP : ∀ u, f u ∈ P := fun u => by
    simp only [f]
    split_ifs <;> assumption
  have hfspec : ∀ u, (u ∈ B₁ → f u = B₁) ∧ (u ∈ B₂ → f u = B₂) ∧ (u ∈ B₃ → f u = B₃) := by
    intro u
    refine ⟨fun h => ite_eq_left h, fun h => ?_, fun h => ?_⟩
    · simp only [f, ite_eq_right (disjoint_right.1 d₁₂ h), ite_eq_left h]
    · simp only [f, ite_eq_right (disjoint_right.1 d₁₃ h), ite_eq_right (disjoint_right.1 d₂₃ h)]
  -- two species of the quartet tree have the same image exactly when they lie in the same block
  have hfeq : ∀ u ∈ s.taxa, ∀ v ∈ s.taxa, f u = f v ↔ SamePart B₁ B₂ B₃ u v := by
    intro u hu v hv
    have hv' := hfmem v hv
    have hu₀ := hcB hu
    simp only [mem_union] at hu₀
    constructor
    · intro h
      rcases hu₀ with (h1 | h2) | h3
      · rw [(hfspec u).1 h1] at h
        exact Or.inl ⟨h1, h ▸ hv'⟩
      · rw [(hfspec u).2.1 h2] at h
        exact Or.inr (Or.inl ⟨h2, h ▸ hv'⟩)
      · rw [(hfspec u).2.2 h3] at h
        exact Or.inr (Or.inr ⟨h3, h ▸ hv'⟩)
    · rintro (⟨h1, h1'⟩ | ⟨h2, h2'⟩ | ⟨h3, h3'⟩)
      · rw [(hfspec u).1 h1, (hfspec v).1 h1']
      · rw [(hfspec u).2.1 h2, (hfspec v).2.1 h2']
      · rw [(hfspec u).2.2 h3, (hfspec v).2.2 h3']
  obtain ⟨z₁, hz₁⟩ := a₁
  obtain ⟨z₂, hz₂⟩ := a₂
  obtain ⟨z₃, hz₃⟩ := a₃
  have hz₁t := (mem_inter.1 hz₁).1
  have hz₂t := (mem_inter.1 hz₂).1
  have hz₃t := (mem_inter.1 hz₃).1
  -- the same part of the tripartition, the same block of the node
  have same : ∀ u ∈ s.taxa, ∀ v ∈ s.taxa, SamePart A₁ A₂ A₃ u v ↔ f u = f v := fun u hu v hv => by
    rw [hfeq u hu v hv, (hA.samePart_iff h₁₂ h₁₃ h₂₃ hu hv), (hB.samePart_iff d₁₂ d₁₃ d₂₃ hu hv)]
  have p₁₂ : ¬ SamePart A₁ A₂ A₃ z₁ z₂ := by
    unfold SamePart
    have := (mem_inter.1 hz₁).2
    have := (mem_inter.1 hz₂).2
    rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact disjoint_left.1 h₁₂ h ‹z₂ ∈ A₂›
    · exact disjoint_left.1 h₁₂ ‹z₁ ∈ A₁› h
    · exact disjoint_left.1 h₁₃ ‹z₁ ∈ A₁› h
  have p₁₃ : ¬ SamePart A₁ A₂ A₃ z₁ z₃ := by
    unfold SamePart
    have := (mem_inter.1 hz₁).2
    have := (mem_inter.1 hz₃).2
    rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact disjoint_left.1 h₁₃ h ‹z₃ ∈ A₃›
    · exact disjoint_left.1 h₁₂ ‹z₁ ∈ A₁› h
    · exact disjoint_left.1 h₁₃ ‹z₁ ∈ A₁› h
  have p₂₃ : ¬ SamePart A₁ A₂ A₃ z₂ z₃ := by
    unfold SamePart
    have := (mem_inter.1 hz₂).2
    have := (mem_inter.1 hz₃).2
    rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
    · exact disjoint_left.1 h₁₂ h ‹z₂ ∈ A₂›
    · exact disjoint_left.1 h₂₃ h ‹z₃ ∈ A₃›
    · exact disjoint_left.1 h₂₃ ‹z₂ ∈ A₂› h
  refine ⟨(f z₁, f z₂, f z₃), ?_, ?_⟩
  · simp only [orderings, mem_filter, mem_product]
    exact ⟨⟨hfP _, hfP _, hfP _⟩, fun h => p₁₂ ((same _ hz₁t _ hz₂t).2 h),
      fun h => p₁₃ ((same _ hz₁t _ hz₃t).2 h), fun h => p₂₃ ((same _ hz₂t _ hz₃t).2 h)⟩
  · -- every species lies in the cell of its part
    have hcell : ∀ u ∈ s.taxa, (u ∈ A₁ ∧ u ∈ f z₁) ∨ (u ∈ A₂ ∧ u ∈ f z₂) ∨ (u ∈ A₃ ∧ u ∈ f z₃) := by
      intro u hu
      have := hcA hu
      simp only [mem_union] at this
      rcases this with (h | h) | h
      · refine Or.inl ⟨h, ?_⟩
        rw [← (same u hu z₁ hz₁t).1 (Or.inl ⟨h, (mem_inter.1 hz₁).2⟩)]
        exact hfmem u hu
      · refine Or.inr (Or.inl ⟨h, ?_⟩)
        rw [← (same u hu z₂ hz₂t).1 (Or.inr (Or.inl ⟨h, (mem_inter.1 hz₂).2⟩))]
        exact hfmem u hu
      · refine Or.inr (Or.inr ⟨h, ?_⟩)
        rw [← (same u hu z₃ hz₃t).1 (Or.inr (Or.inr ⟨h, (mem_inter.1 hz₃).2⟩))]
        exact hfmem u hu
    have c₁₂ : Disjoint (A₁ ∩ f z₁) (A₂ ∩ f z₂) := h₁₂.mono inter_subset_left inter_subset_left
    have c₁₃ : Disjoint (A₁ ∩ f z₁) (A₃ ∩ f z₃) := h₁₃.mono inter_subset_left inter_subset_left
    have c₂₃ : Disjoint (A₂ ∩ f z₂) (A₃ ∩ f z₃) := h₂₃.mono inter_subset_left inter_subset_left
    refine (isAnchoredAt_iff c₁₂ c₁₃ c₂₃ s).2 ⟨fun u hu => ?_, ⟨z₁, ?_⟩, ⟨z₂, ?_⟩, ⟨z₃, ?_⟩,
      Q, hA.1, ?_⟩
    · rcases hcell u hu with h | h | h <;> simp [h]
    · exact mem_inter.2 ⟨hz₁t, mem_inter.2 ⟨(mem_inter.1 hz₁).2, hfmem z₁ hz₁t⟩⟩
    · exact mem_inter.2 ⟨hz₂t, mem_inter.2 ⟨(mem_inter.1 hz₂).2, hfmem z₂ hz₂t⟩⟩
    · exact mem_inter.2 ⟨hz₃t, mem_inter.2 ⟨(mem_inter.1 hz₃).2, hfmem z₃ hz₃t⟩⟩
    · -- the cherry `Q` lies in one cell
      have hQt := s.subset_taxa hA.1
      have hQne : Q.Nonempty := by
        rw [← card_pos, s.card_of_mem hA.1]
        norm_num
      obtain ⟨q, hq⟩ := hQne
      have hall : ∀ u ∈ Q, ∀ v ∈ Q, f u = f v := fun u hu v hv =>
        (same u (hQt hu) v (hQt hv)).1 ((hA.samePart_iff h₁₂ h₁₃ h₂₃ (hQt hu) (hQt hv)).2
          (Or.inr ⟨hu, hv⟩))
      rcases hA.2.2 with hQ₁ | hQ₂ | hQ₃
      · refine Or.inl fun u hu => mem_inter.2 ⟨hQ₁ hu, ?_⟩
        rw [← (same u (hQt hu) z₁ hz₁t).1 (Or.inl ⟨hQ₁ hu, (mem_inter.1 hz₁).2⟩)]
        exact hfmem u (hQt hu)
      · refine Or.inr (Or.inl fun u hu => mem_inter.2 ⟨hQ₂ hu, ?_⟩)
        rw [← (same u (hQt hu) z₂ hz₂t).1 (Or.inr (Or.inl ⟨hQ₂ hu, (mem_inter.1 hz₂).2⟩))]
        exact hfmem u (hQt hu)
      · refine Or.inr (Or.inr fun u hu => mem_inter.2 ⟨hQ₃ hu, ?_⟩)
        rw [← (same u (hQt hu) z₃ hz₃t).1 (Or.inr (Or.inr ⟨hQ₃ hu, (mem_inter.1 hz₃).2⟩))]
        exact hfmem u (hQt hu)

omit [Fintype X] in
/-- The parts of a numbering of the blocks of a node are pairwise disjoint. -/
theorem disjoint_of_mem_orderings {P : Finset (Finset X)}
    (hP : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) {t : Finset X × Finset X × Finset X}
    (ht : t ∈ orderings P) :
    Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2 := by
  simp only [orderings, mem_filter, mem_product] at ht
  obtain ⟨⟨h1, h2, h3⟩, n12, n13, n23⟩ := ht
  exact ⟨hP _ h1 _ h2 n12, hP _ h1 _ h3 n13, hP _ h2 _ h3 n23⟩

omit [Fintype X] in
/-- Two species in one of three parts lie in the same part. -/
theorem samePart_of_mem {D₁ D₂ D₃ D : Finset X} (hD : D ∈ ({D₁, D₂, D₃} : Finset (Finset X)))
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) : SamePart D₁ D₂ D₃ x y := by
  simp only [mem_insert, mem_singleton] at hD
  rcases hD with rfl | rfl | rfl
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr (Or.inl ⟨hx, hy⟩)
  · exact Or.inr (Or.inr ⟨hx, hy⟩)

omit [Fintype X] in
/-- A quartet tree associated with three distinct blocks of a node, with its cherry `Q` inside one of
them, is split at the node: the node separates the two species of its other cherry from `Q`. -/
theorem IsAnchoredWith.separates {P : Finset (Finset X)} {D₁ D₂ D₃ : Finset X} (h₁ : D₁ ∈ P)
    (h₂ : D₂ ∈ P) (h₃ : D₃ ∈ P) (d₁₂ : Disjoint D₁ D₂) (d₁₃ : Disjoint D₁ D₃)
    (d₂₃ : Disjoint D₂ D₃) {Q : Finset X} {s : QuartetTree X} (h : IsAnchoredWith D₁ D₂ D₃ Q s)
    {a b : X} (hab : ({a, b} : Finset X) ∈ s.val) (hQ : ({a, b} : Finset X) ≠ Q) :
    Separates P a b Q := by
  obtain ⟨hcov, -⟩ := (isAnchoredAt_iff d₁₂ d₁₃ d₂₃ s).1 h.2.1
  have hdis : Disjoint ({a, b} : Finset X) Q := s.property.2.2 _ hab _ h.1 hQ
  have hab2 := s.card_of_mem hab
  have habne : a ≠ b := fun e => by simp [e] at hab2
  have ha : a ∈ s.taxa := s.subset_taxa hab (by simp)
  have hb : b ∈ s.taxa := s.subset_taxa hab (by simp)
  have haQ : a ∉ Q := disjoint_left.1 hdis (by simp)
  have hbQ : b ∉ Q := disjoint_left.1 hdis (by simp)
  have where_ : ∀ {x : X}, x ∈ s.taxa → ∃ D ∈ ({D₁, D₂, D₃} : Finset (Finset X)), x ∈ D :=
    fun hx => by
      have := hcov hx
      simp only [mem_union] at this
      rcases this with (h | h) | h
      · exact ⟨D₁, by simp, h⟩
      · exact ⟨D₂, by simp, h⟩
      · exact ⟨D₃, by simp, h⟩
  obtain ⟨q, hq⟩ : Q.Nonempty := by
    rw [← card_pos, s.card_of_mem h.1]
    norm_num
  have hqt := s.subset_taxa h.1 hq
  obtain ⟨Da, hDa, haD⟩ := where_ ha
  obtain ⟨Db, hDb, hbD⟩ := where_ hb
  obtain ⟨DQ, hDQ, hQD⟩ : ∃ D ∈ ({D₁, D₂, D₃} : Finset (Finset X)), Q ⊆ D := by
    rcases h.2.2 with h | h | h
    · exact ⟨D₁, by simp, h⟩
    · exact ⟨D₂, by simp, h⟩
    · exact ⟨D₃, by simp, h⟩
  have nsame : ∀ {x y : X} {D : Finset X}, x ∈ s.taxa → y ∈ s.taxa →
      D ∈ ({D₁, D₂, D₃} : Finset (Finset X)) → x ∈ D → y ∈ D → x = y ∨ (x ∈ Q ∧ y ∈ Q) :=
    fun hx hy hD hxD hyD => (h.samePart_iff d₁₂ d₁₃ d₂₃ hx hy).1 (samePart_of_mem hD hxD hyD)
  have hsub : ({D₁, D₂, D₃} : Finset (Finset X)) ⊆ P := by
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;> assumption
  refine ⟨Da, hsub hDa, Db, hsub hDb, DQ, hsub hDQ, fun e => ?_, fun e => ?_, fun e => ?_, haD, hbD,
    hQD⟩
  · rcases nsame ha hb hDa haD (e ▸ hbD) with e' | ⟨e', -⟩
    · exact habne e'
    · exact haQ e'
  · rcases nsame ha hqt hDa haD (e ▸ hQD hq) with e' | ⟨e', -⟩
    · exact haQ (e' ▸ hq)
    · exact haQ e'
  · rcases nsame hb hqt hDb hbD (e ▸ hQD hq) with e' | ⟨e', -⟩
    · exact hbQ (e' ▸ hq)
    · exact hbQ e'

/-- **What `QI` counts** (`supp:QI`). For three pairwise disjoint sets `M = (A₁|A₂|A₃)` and a
partition `M'` of the species into three nonempty parts, `QI(M, M')` is the number of quartet trees
associated with both `M` and `M'` with the same cherry inside a part of each. In the supplement `M`
is a tripartition too; the count does not need its parts to cover the species. -/
theorem qi_eq_card {A₁ A₂ A₃ B₁ B₂ B₃ : Finset X} (hA₁₂ : Disjoint A₁ A₂) (hA₁₃ : Disjoint A₁ A₃)
    (hA₂₃ : Disjoint A₂ A₃) (hB₁₂ : Disjoint B₁ B₂)
    (hB₁₃ : Disjoint B₁ B₃) (hB₂₃ : Disjoint B₂ B₃) (hB : B₁ ∪ B₂ ∪ B₃ = univ)
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hB₃ : B₃.Nonempty) :
    QI A₁ A₂ A₃ B₁ B₂ B₃ =
      #(univ.filter fun s : QuartetTree X =>
        ∃ Q, IsAnchoredWith A₁ A₂ A₃ Q s ∧ IsAnchoredWith B₁ B₂ B₃ Q s) := by
  have ne : ∀ {B C : Finset X}, B.Nonempty → Disjoint B C → B ≠ C := fun ⟨x, hx⟩ hd e =>
    disjoint_left.1 hd hx (e ▸ hx)
  have hne₁₂ := ne hB₁ hB₁₂
  have hne₁₃ := ne hB₁ hB₁₃
  have hne₂₃ := ne hB₂ hB₂₃
  have hP : ∀ B ∈ ({B₁, B₂, B₃} : Finset (Finset X)), ∀ C ∈ ({B₁, B₂, B₃} : Finset (Finset X)),
      B ≠ C → Disjoint B C := by
    intro B hB C hC hBC
    simp only [mem_insert, mem_singleton] at hB hC
    rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;>
      first | exact absurd rfl hBC | assumption | exact Disjoint.symm ‹_›
  rw [← qiNode_eq_QI A₁ A₂ A₃ hne₁₂ hne₁₃ hne₂₃, ← card_filter_cellAnchored hA₁₂ hA₁₃ hA₂₃ hP]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨dt₁₂, dt₁₃, dt₂₃⟩ := disjoint_of_mem_orderings hP ht
    obtain ⟨Q, hQA, hQ, hat, hQt⟩ := h.isAnchoredWith hA₁₂ hA₁₃ hA₂₃ dt₁₂ dt₁₃ dt₂₃
    obtain ⟨-, m₁, m₂, m₃, -⟩ := (isAnchoredAt_iff dt₁₂ dt₁₃ dt₂₃ s).1 hat
    rw [orderings_three hne₁₂ hne₁₃ hne₂₃] at ht
    simp only [mem_insert, mem_singleton] at ht
    refine ⟨Q, hQA, hQ, (isAnchoredAt_iff hB₁₂ hB₁₃ hB₂₃ s).2 ⟨by rw [hB]; exact subset_univ _,
      ?_, ?_, ?_, Q, hQ, ?_⟩, ?_⟩ <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at m₁ m₂ m₃ hQt ⊢ <;> tauto
  · rintro ⟨Q, hQA, hQB⟩
    exact exists_cellAnchored hA₁₂ hA₁₃ hA₂₃ (by simp) (by simp) (by simp) hB₁₂ hB₁₃ hB₂₃ hQA hQB

/-- **`QI` is not the number of quartet trees mapped to both** (`supp:QI:counterexample`). For the
two nodes `({a, b}|{c}|{d})` and `({a}|{b}|{c, d})` of the tree `ab|cd`, the quartet tree `ab|cd`
is associated with both, and `QI` is `0`. -/
theorem qi_ne_card_anchoredAt_both :
    QI ({0, 1} : Finset (Fin 4)) {2} {3} {0} {1} {2, 3} = 0 ∧
      ∃ s : QuartetTree (Fin 4), IsAnchoredAt {0, 1} {2} {3} s ∧ IsAnchoredAt {0} {1} {2, 3} s := by
  refine ⟨by decide, ⟨{{0, 1}, {2, 3}}, by unfold IsQuartetTree; decide⟩, Or.inr (Or.inl ?_), Or.inl ?_⟩
  · exact ⟨2, by decide, 3, by decide, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide, by decide⟩

/-- For one binary gene tree `g`, the quartet trees of `g` associated with three pairwise disjoint
sets `N` number `∑_{M ∈ Tri(g)} QI(N, M)`: each falls, by Lemma 1, at exactly one node of `g`, the
one that splits its cherry across two parts of `N`. -/
theorem per_tree {g : Finset (Finset X)} (hg : IsBinaryTree g) {A₁ A₂ A₃ : Finset X}
    (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃)
    :
    #(univ.filter fun s => IsAnchoredAt A₁ A₂ A₃ s ∧ Displays g s) =
      ∑ P ∈ vertices g, qiNode A₁ A₂ A₃ P := by
  have hU := hg.isUnrootedTree
  have hVd : ∀ P ∈ vertices g, ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C := fun P hP =>
    (mem_filter.1 hP).2.pairwiseDisjoint
  have hsum : ∑ P ∈ vertices g, qiNode A₁ A₂ A₃ P = ∑ P ∈ vertices g,
      #(univ.filter fun s => ∃ t ∈ orderings P, CellAnchored A₁ A₂ A₃ t s) :=
    sum_congr rfl fun P hP => (card_filter_cellAnchored h₁₂ h₁₃ h₂₃ (hVd P hP)).symm
  -- the quartet tree split at a node: the node that separates its cherry
  have node : ∀ {P : Finset (Finset X)} {t : Finset X × Finset X × Finset X} {s : QuartetTree X},
      P ∈ vertices g → t ∈ orderings P → CellAnchored A₁ A₂ A₃ t s →
        ∃ Q, IsAnchoredWith A₁ A₂ A₃ Q s ∧ ∀ a b, ({a, b} : Finset X) ∈ s.val →
          ({a, b} : Finset X) ≠ Q → Separates P a b Q := by
    intro P t s hP ht h
    obtain ⟨d₁, d₂, d₃⟩ := disjoint_of_mem_orderings (hVd P hP) ht
    obtain ⟨Q, hQA, hQt⟩ := h.isAnchoredWith h₁₂ h₁₃ h₂₃ d₁ d₂ d₃
    simp only [orderings, mem_filter, mem_product] at ht
    exact ⟨Q, hQA, fun a b hab hne => hQt.separates ht.1.1 ht.1.2.1 ht.1.2.2 d₁ d₂ d₃ hab hne⟩
  rw [hsum, ← card_biUnion]
  · congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨ha, hd⟩
      obtain ⟨-, -, -, -, Q, hQ, hQp⟩ := (isAnchoredAt_iff h₁₂ h₁₃ h₂₃ s).1 ha
      have hQA : IsAnchoredWith A₁ A₂ A₃ Q s := ⟨hQ, ha, hQp⟩
      -- the other cherry, `a b`, and the node of `g` that separates `a`, `b` from `Q`
      have hR := s.sdiff_mem hQ
      obtain ⟨a, b, -, hReq⟩ := card_eq_two.1 (s.card_of_mem hR)
      obtain ⟨y₁, y₂, -, hQeq⟩ := card_eq_two.1 (s.card_of_mem hQ)
      have hab : ({a, b} : Finset X) ∈ s.val := hReq ▸ hR
      have hne : ({a, b} : Finset X) ≠ Q := by
        intro e
        obtain ⟨q, hq⟩ : Q.Nonempty := by
          rw [← card_pos, s.card_of_mem hQ]
          norm_num
        have : q ∈ s.taxa \ Q := by rw [hReq, e]; exact hq
        exact (mem_sdiff.1 this).2 hq
      obtain ⟨u, v, -, hf, hsep, -⟩ :=
        lemma1 hg.isUnrootedTree hd hab (hQeq ▸ hQ) (by rw [← hQeq]; exact hne)
      have hu : u ∈ vertices g := by
        have : u ∈ (vertices g).filter (fun P => IsAnchoredAtVertex P s) := by
          rw [hf]
          simp
        exact (mem_filter.1 this).1
      rw [← hQeq] at hsep
      obtain ⟨Ba, hBa, Bb, hBb, BQ, hBQ, n₁, n₂, n₃, haB, hbB, hQB⟩ := hsep
      have hV := (mem_filter.1 hu).2
      have dab := hV.pairwiseDisjoint _ hBa _ hBb n₁
      have daQ := hV.pairwiseDisjoint _ hBa _ hBQ n₂
      have dbQ := hV.pairwiseDisjoint _ hBb _ hBQ n₃
      have hsplit : IsSplitBy Ba Bb BQ s := by
        refine ⟨a, haB, b, hbB, hab, ?_⟩
        have : s.taxa \ {a, b} = Q := by
          rw [← hReq, sdiff_sdiff_right_self, inter_eq_right.2 (s.subset_taxa hQ)]
        rw [this]
        exact hQB
      obtain ⟨t, ht, hc⟩ := exists_cellAnchored h₁₂ h₁₃ h₂₃ hBa hBb hBQ dab daQ dbQ hQA
        ⟨hQ, Or.inl hsplit, Or.inr (Or.inr hQB)⟩
      exact ⟨u, hu, t, ht, hc⟩
    · rintro ⟨P, hP, t, ht, h⟩
      obtain ⟨d₁, d₂, d₃⟩ := disjoint_of_mem_orderings (hVd P hP) ht
      obtain ⟨Q, hQA, hQt⟩ := h.isAnchoredWith h₁₂ h₁₃ h₂₃ d₁ d₂ d₃
      simp only [orderings, mem_filter, mem_product] at ht
      refine ⟨hQA.2.1, IsAnchoredAtVertex.displays (mem_filter.1 hP).2
        ⟨t.1, ht.1.1, t.2.1, ht.1.2.1, t.2.2, ht.1.2.2, ht.2.1, ht.2.2.1, ht.2.2.2, hQt.2.1⟩⟩
  · -- a quartet tree is counted at one node only
    intro P hP P' hP' hne
    refine disjoint_filter.2 fun s _ h h' => hne ?_
    obtain ⟨t, ht, hc⟩ := h
    obtain ⟨t', ht', hc'⟩ := h'
    obtain ⟨Q, hQA, hsep⟩ := node hP ht hc
    obtain ⟨Q', hQA', hsep'⟩ := node hP' ht' hc'
    have hQQ : Q = Q' := hQA.unique h₁₂ h₁₃ h₂₃ hQA'
    subst hQQ
    obtain ⟨a, b, -, hReq⟩ := card_eq_two.1 (s.card_of_mem (s.sdiff_mem hQA.1))
    have hab : ({a, b} : Finset X) ∈ s.val := hReq ▸ s.sdiff_mem hQA.1
    have hne' : ({a, b} : Finset X) ≠ Q := by
      intro e
      obtain ⟨q, hq⟩ : Q.Nonempty := by
        rw [← card_pos, s.card_of_mem hQA.1]
        norm_num
      have : q ∈ s.taxa \ Q := by rw [hReq, e]; exact hq
      exact (mem_sdiff.1 this).2 hq
    obtain ⟨q, hq⟩ : Q.Nonempty := by
      rw [← card_pos, s.card_of_mem hQA.1]
      norm_num
    obtain ⟨h1, h2⟩ := (hsep a b hab hne').joinsAt (mem_filter.1 hP).2 hq
    obtain ⟨h1', h2'⟩ := (hsep' a b hab hne').joinsAt (mem_filter.1 hP').2 hq
    exact JoinsAt.unique hU h1 h1' h2 h2'

/-- **The weight of a tripartition, from the gene trees** (`supp:W`, Mirarab et al. 2014, Supplement,
Section 1; Section 2: "we just need to find the intersection of clusters of the tripartition and all
the tripartitions from all gene trees"). For binary gene trees `𝒯` and three pairwise disjoint
sets of species `N = (A₁|A₂|A₃)`, the total weight `W(N)` of the quartet trees associated with `N`,
each weighted by the number of gene trees that induce it, is `∑_{g ∈ G} ∑_{M ∈ Tri(g)} QI(N, M)`. In
the supplement `N` is a tripartition of the species; the formula does not need its parts to cover
them. -/
theorem supp_W {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃)
    :
    tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, ∑ P ∈ vertices (𝒯 i), (qiNode A₁ A₂ A₃ P : ℝ) := by
  have hswap : tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, (#(univ.filter fun s => IsAnchoredAt A₁ A₂ A₃ s ∧ Displays (𝒯 i) s) : ℝ) := by
    unfold tripartitionWeight geneWeight quartetCount
    have : ∀ s : QuartetTree X, (if IsAnchoredAt A₁ A₂ A₃ s then
        (#(univ.filter fun i => Displays (id (𝒯 i)) s) : ℝ) else 0) =
        ∑ i, if IsAnchoredAt A₁ A₂ A₃ s ∧ Displays (𝒯 i) s then (1 : ℝ) else 0 := by
      intro s
      split_ifs with h
      · rw [sum_boole]
        simp [h]
      · simp [h]
    simp_rw [this]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_boole _ _
  rw [hswap]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_sum, per_tree (h𝒯 i) h₁₂ h₁₃ h₂₃]

end Astral
