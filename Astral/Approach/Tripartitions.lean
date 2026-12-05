module

public import Astral.Approach.MQSST
public import Phylogenetics.Tree.Metric
public import Phylogenetics.Tree.Detach
public import Astral.Basic.Finset

/-!
# Tripartitions, and the two nodes of a quartet tree

Mirarab et al. 2014, Section 2, and its supplement, Section 1 (Lemma 1, the count `F`). Deleting a
node `x` of an unrooted binary tree `T` separates it into three parts `A`, `B`, `C`, the
tripartition `Tri(x) = (A|B|C)`. A quartet tree `x₁x₂|y₁y₂` induced by `T` is associated with
exactly two nodes: the node `u` where `x₁`, `x₂` lie on two sides and `y₁`, `y₂` on the third, and
the node `v` where the roles are exchanged (Lemma 1). The number of quartet trees associated with a
node whose parts have `a`, `b`, `c` species is `F(a, b, c) = abc(a + b + c - 3)/2`.

## Conventions

* A node of degree at least three of an unrooted tree `T` is its partition of the species into
  the sides of the edges at the node (`Phylogenetics.IsVertexPartition`); `vertices T` is the set
  of them. In a binary tree they have three blocks, the tripartitions.
* A quartet tree is associated with the tripartition `(A|B|C)` when one of its cherries has its
  two taxa in two of the parts and the other cherry lies in the third part
  (`Phylogenetics.IsAnchoredAt`). The supplement's sentence defining "mapped" by the leaf set alone
  (`IsMappedByLeafSet`) agrees with it for the quartet trees of `T` at the nodes of `T`
  (`isMappedByLeafSet_iff`), not in general (`isMappedByLeafSet_not_isAnchoredAt`).
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics Phylogenetics.TreeMetric
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The nodes of degree at least three of the tree `T`, as the partitions of the species that they
induce. -/
def vertices (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  univ.filter fun P => IsVertexPartition T P

/-- At the node with partition `P`, the species `a` and `b` lie on two different sides and the set
`C` lies in a third side. -/
def Separates (P : Finset (Finset X)) (a b : X) (C : Finset X) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, ∃ D ∈ P, A ≠ B ∧ A ≠ D ∧ B ≠ D ∧ a ∈ A ∧ b ∈ B ∧ C ⊆ D

/-- The quartet tree `s` is associated with the node with partition `P`: it is associated with the
tripartition formed by three distinct blocks of `P`. -/
def IsAnchoredAtVertex (P : Finset (Finset X)) (s : QuartetTree X) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, ∃ C ∈ P, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ IsAnchoredAt A B C s

/-- The nodes of a binary tree are tripartitions: partitions of the species into three sides. Four
species from four blocks would form a quartet that the tree does not resolve. -/
theorem card_eq_three_of_mem_vertices {T : Finset (Finset X)} (hT : IsBinaryTree T)
    {P : Finset (Finset X)} (hP : P ∈ vertices T) : #P = 3 := by
  have hV : IsVertexPartition T P := (mem_filter.1 hP).2
  have hU := hT.isUnrootedTree
  refine le_antisymm (not_lt.1 fun h4 => ?_) hV.three_le
  obtain ⟨Q, hQP, hQ4⟩ := exists_subset_card_eq (show 4 ≤ #P by omega)
  have hne : ∀ B ∈ P, B.Nonempty := fun B hB => hU.nonempty_of_mem (hV.mem B hB)
  let f : Q → X := fun B => (hne B.1 (hQP B.2)).choose
  have hfmem : ∀ B : Q, f B ∈ B.1 := fun B => (hne B.1 (hQP B.2)).choose_spec
  have hfinj : Function.Injective f := by
    intro B₁ B₂ h
    by_contra hne'
    have hd := hV.pairwiseDisjoint B₁.1 (hQP B₁.2) B₂.1 (hQP B₂.2)
      (fun h' => hne' (Subtype.ext h'))
    exact disjoint_left.1 hd (hfmem B₁) (h ▸ hfmem B₂)
  have hq : #(univ.image f) = 4 := by
    rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe, hQ4]
  have hdist : InDistinctBlocks P (univ.image f) := by
    intro B hB
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha1, ha2⟩ := mem_inter.1 ha
    obtain ⟨hb1, hb2⟩ := mem_inter.1 hb
    obtain ⟨B₁, -, rfl⟩ := mem_image.1 ha2
    obtain ⟨B₂, -, rfl⟩ := mem_image.1 hb2
    have e1 : B = B₁.1 := eq_of_mem_block hV hB (hQP B₁.2) ha1 (hfmem B₁)
    have e2 : B = B₂.1 := eq_of_mem_block hV hB (hQP B₂.2) hb1 (hfmem B₂)
    rw [Subtype.ext (e1.symm.trans e2)]
  obtain ⟨s, hs, hd⟩ := hT.exists_displays hq
  exact not_displays_of_inDistinctBlocks hV (by rwa [mem_treesOn.1 hs]) hd

omit [Fintype X] [DecidableEq X] in
/-- `Separates` is symmetric in the two separated species. -/
theorem Separates.symm {P : Finset (Finset X)} {a b : X} {C : Finset X} (h : Separates P a b C) :
    Separates P b a C := by
  obtain ⟨A, hA, B, hB, D, hD, hAB, hAD, hBD, ha, hb, hC⟩ := h
  exact ⟨B, hB, A, hA, D, hD, hAB.symm, hBD, hAD, hb, ha, hC⟩

/-- At a node that separates `a` and `b` from the set `C ∋ c`, the node lies on the path from `a` to
`c`, and the path from `b` joins it there. -/
theorem Separates.joinsAt {T P : Finset (Finset X)} (hV : IsVertexPartition T P) {a b c : X}
    {C : Finset X} (h : Separates P a b C) (hc : c ∈ C) :
    P ∈ pathNodes T a c ∧ JoinsAt P a c b := by
  obtain ⟨A, hA, B, hB, D, hD, hAB, hAD, hBD, ha, hb, hC⟩ := h
  have hcD := hC hc
  have hba : blockOf P a = A := blockOf_eq hV hA ha
  have hbc : blockOf P c = D := blockOf_eq hV hD hcD
  refine ⟨mem_pathNodes.2 ⟨hV, fun E hE haE hcE => ?_⟩, ?_, ?_⟩
  · have := eq_of_mem_block hV hE hA haE ha
    subst this
    exact hAD (eq_of_mem_block hV hE hD hcE hcD)
  · rw [hba]
    exact fun hbA => hAB (eq_of_mem_block hV hA hB hbA hb)
  · rw [hbc]
    exact fun hbD => hBD (eq_of_mem_block hV hB hD hb hbD)

omit [Fintype X] in
/-- A node that separates the two species of a cherry from the other cherry is a node where the
quartet tree maps. -/
theorem Separates.isAnchoredAtVertex {P : Finset (Finset X)} {s : QuartetTree X} {a b : X}
    (h : Separates P a b (s.taxa \ {a, b})) (hab : ({a, b} : Finset X) ∈ s.val) :
    IsAnchoredAtVertex P s := by
  obtain ⟨A, hA, B, hB, D, hD, hAB, hAD, hBD, ha, hb, hC⟩ := h
  exact ⟨A, hA, B, hB, D, hD, hAB, hAD, hBD, Or.inl ⟨a, ha, b, hb, hab, hC⟩⟩

omit [Fintype X] in
/-- A node where a quartet tree maps separates the two species of one of its cherries from the
other cherry. -/
theorem IsAnchoredAtVertex.exists_separates {P : Finset (Finset X)} {s : QuartetTree X}
    (h : IsAnchoredAtVertex P s) :
    ∃ a b, ({a, b} : Finset X) ∈ s.val ∧ Separates P a b (s.taxa \ {a, b}) := by
  obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC, h⟩ := h
  rcases h with ⟨a, ha, b, hb, hab, hsub⟩ | ⟨a, ha, b, hb, hab, hsub⟩ | ⟨a, ha, b, hb, hab, hsub⟩
  · exact ⟨a, b, hab, A, hA, B, hB, C, hC, hAB, hAC, hBC, ha, hb, hsub⟩
  · exact ⟨a, b, hab, B, hB, C, hC, A, hA, hBC, hAB.symm, hAC.symm, ha, hb, hsub⟩
  · exact ⟨a, b, hab, C, hC, A, hA, B, hB, hAC.symm, hBC.symm, hAB, ha, hb, hsub⟩

/-- A quartet tree that maps to a node of a tree is induced by the tree: the block holding its other
cherry is a side of the tree. -/
theorem IsAnchoredAtVertex.displays {T P : Finset (Finset X)} (hV : IsVertexPartition T P)
    {s : QuartetTree X} (h : IsAnchoredAtVertex P s) : Displays T s := by
  obtain ⟨a, b, hab, A, hA, B, hB, D, hD, hAB, hAD, hBD, ha, hb, hC⟩ := h.exists_separates
  refine ⟨D, hV.mem D hD, ?_⟩
  have hsd := s.sdiff_mem hab
  have hDa : a ∉ D := fun h => hAD (eq_of_mem_block hV hA hD ha h)
  have hDb : b ∉ D := fun h => hBD (eq_of_mem_block hV hB hD hb h)
  have : D ∩ s.taxa = s.taxa \ {a, b} := by
    ext z
    simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hzD, hz⟩
      refine ⟨hz, ?_⟩
      rintro (rfl | rfl)
      · exact hDa hzD
      · exact hDb hzD
    · rintro ⟨hz, hzab⟩
      exact ⟨hC (mem_sdiff.2 ⟨hz, by simpa using hzab⟩), hz⟩
  rwa [this]

/-- **Lemma 1** (`supp:lemma1`, Mirarab et al. 2014, Supplement, Section 1). For each quartet tree
`x₁x₂|y₁y₂` induced by an unrooted binary tree, there are exactly two nodes `u` and `v` where the
quartet tree maps: `Tri(u)` has `x₁` on one side, `x₂` on another side, and `y₁, y₂` on the third
side, and `Tri(v)` has `y₁` on one side, `y₂` on another side, and `x₁, x₂` on the third side.

As in the supplement, `u` is the node where the path from `x₂` joins the path from `x₁` to `y₁`,
and `v` the node where the path from `y₂` joins the path from `y₁` to `x₁`. The supplement's step
"it is easy to show that the paths from `x₁` and `x₂` to `y₂` first join each other at the same
exact node `u`" is the fact that `y₁` and `y₂` lie on one side of `Tri(u)`: the side of the tree
that separates the two cherries of the quartet tree has `x₁` and `x₂`, which `u` separates, so its
complement, which holds `y₁` and `y₂`, lies on one side of `u`. Then `u ≠ v`, since `v` separates
`y₁` from `y₂`. The argument does not use that the tree is binary: the statement holds for every
unrooted tree that induces the quartet tree, at its nodes of degree three or more. -/
theorem lemma1 {T : Finset (Finset X)} (hU : IsUnrootedTree T) {s : QuartetTree X}
    (hs : Displays T s) {x₁ x₂ y₁ y₂ : X} (hx : ({x₁, x₂} : Finset X) ∈ s.val)
    (hy : ({y₁, y₂} : Finset X) ∈ s.val) (hxy : ({x₁, x₂} : Finset X) ≠ {y₁, y₂}) :
    ∃ u v, u ≠ v ∧ (vertices T).filter (fun P => IsAnchoredAtVertex P s) = {u, v} ∧
      Separates u x₁ x₂ {y₁, y₂} ∧ Separates v y₁ y₂ {x₁, x₂} := by
  -- the cherries
  have hyx : s.taxa \ {x₁, x₂} = {y₁, y₂} := by
    have h := s.eq_pair_of_mem hx
    have : ({y₁, y₂} : Finset X) ∈ ({{x₁, x₂}, s.taxa \ {x₁, x₂}} : Finset (Finset X)) := h ▸ hy
    rcases mem_insert.1 this with h' | h'
    · exact absurd h'.symm hxy
    · exact (mem_singleton.1 h').symm
  have hxy' : s.taxa \ {y₁, y₂} = {x₁, x₂} := by
    have h := s.eq_pair_of_mem hy
    have : ({x₁, x₂} : Finset X) ∈ ({{y₁, y₂}, s.taxa \ {y₁, y₂}} : Finset (Finset X)) := h ▸ hx
    rcases mem_insert.1 this with h' | h'
    · exact absurd h' hxy
    · exact (mem_singleton.1 h').symm
  have hx2 := s.card_of_mem hx
  have hy2 := s.card_of_mem hy
  have hdisj : Disjoint ({x₁, x₂} : Finset X) {y₁, y₂} := s.property.2.2 _ hx _ hy hxy
  have hx12 : x₁ ≠ x₂ := fun h => by simp [h] at hx2
  have hy12 : y₁ ≠ y₂ := fun h => by simp [h] at hy2
  have hne : ∀ {a b}, a ∈ ({x₁, x₂} : Finset X) → b ∈ ({y₁, y₂} : Finset X) → a ≠ b :=
    fun ha hb hab => disjoint_left.1 hdisj ha (hab ▸ hb)
  have hx₁y₁ : x₁ ≠ y₁ := hne (by simp) (by simp)
  have hx₂y₁ : x₂ ≠ y₁ := hne (by simp) (by simp)
  have hx₁y₂ : x₁ ≠ y₂ := hne (by simp) (by simp)
  have h4 : 2 ≤ Fintype.card X := by
    have := card_le_univ ({x₁, x₂} : Finset X)
    omega
  have hS := hU.isSplitFamily h4
  -- a side of the tree with the cherry `x₁ x₂` on one side and `y₁ y₂` on the other
  obtain ⟨A, hA, hxA, hyA⟩ : ∃ A ∈ T, ({x₁, x₂} : Finset X) ⊆ A ∧ Disjoint A {y₁, y₂} := by
    obtain ⟨A, hA, hAs⟩ := hs
    have ht : s.taxa = {x₁, x₂} ∪ {y₁, y₂} := by
      rw [← hyx, union_sdiff_of_subset (s.subset_taxa hx)]
    rw [s.eq_pair_of_mem hx, hyx] at hAs
    rcases mem_insert.1 hAs with h | h
    · refine ⟨A, hA, fun z hz => (mem_inter.1 (h ▸ hz : z ∈ A ∩ s.taxa)).1, ?_⟩
      refine disjoint_left.2 fun z hzA hzy => ?_
      have : z ∈ A ∩ s.taxa := mem_inter.2 ⟨hzA, ht ▸ mem_union_right _ hzy⟩
      rw [h] at this
      exact disjoint_left.1 hdisj this hzy
    · have h := mem_singleton.1 h
      refine ⟨Aᶜ, hS.compl_mem A hA, fun z hz => mem_compl.2 fun hzA => ?_, ?_⟩
      · have : z ∈ A ∩ s.taxa := mem_inter.2 ⟨hzA, ht ▸ mem_union_left _ hz⟩
        rw [h] at this
        exact disjoint_left.1 hdisj hz this
      · refine disjoint_left.2 fun z hzA hzy => mem_compl.1 hzA ?_
        exact (mem_inter.1 (h ▸ hzy : z ∈ A ∩ s.taxa)).1
  -- `u`: the path from `x₂` joins the path from `x₁` to `y₁` at `u`
  obtain ⟨u, hu, hju⟩ := exists_joinsAt hS hx₁y₁ hx12.symm hx₂y₁
  have hVu : IsVertexPartition T u := (mem_pathNodes.1 hu).1
  have hsepu : Separates u x₁ x₂ {y₁, y₂} := by
    refine ⟨blockOf u x₁, blockOf_mem hVu x₁, blockOf u x₂, blockOf_mem hVu x₂, blockOf u y₁,
      blockOf_mem hVu y₁, fun h => hju.1 (h ▸ mem_blockOf hVu x₂), fun h => ?_,
      fun h => hju.2 (h ▸ mem_blockOf hVu x₂), mem_blockOf hVu x₁, mem_blockOf hVu x₂, ?_⟩
    · exact (mem_pathNodes.1 hu).2 _ (blockOf_mem hVu x₁) (mem_blockOf hVu x₁) (h ▸ mem_blockOf hVu y₁)
    · rcases hVu.edge_in_block A hA with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
      · exfalso
        have hx₁ : x₁ ∈ B := hAB (hxA (by simp))
        have hx₂ : x₂ ∈ B := hAB (hxA (by simp))
        exact hju.1 (by rw [blockOf_eq hVu hB hx₁]; exact hx₂)
      · have hy₁ : y₁ ∈ B := hAB (mem_compl.2 fun h => disjoint_left.1 hyA h (by simp))
        have hy₂ : y₂ ∈ B := hAB (mem_compl.2 fun h => disjoint_left.1 hyA h (by simp))
        rw [blockOf_eq hVu hB hy₁]
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hy₁
        · rw [mem_singleton.1 hz]; exact hy₂
  -- `v`: the path from `y₂` joins the path from `y₁` to `x₁` at `v`
  obtain ⟨v, hv, hjv⟩ := exists_joinsAt hS hx₁y₁.symm hy12.symm hx₁y₂.symm
  have hVv : IsVertexPartition T v := (mem_pathNodes.1 hv).1
  have hsepv : Separates v y₁ y₂ {x₁, x₂} := by
    refine ⟨blockOf v y₁, blockOf_mem hVv y₁, blockOf v y₂, blockOf_mem hVv y₂, blockOf v x₁,
      blockOf_mem hVv x₁, fun h => hjv.1 (h ▸ mem_blockOf hVv y₂), fun h => ?_,
      fun h => hjv.2 (h ▸ mem_blockOf hVv y₂), mem_blockOf hVv y₁, mem_blockOf hVv y₂, ?_⟩
    · exact (mem_pathNodes.1 hv).2 _ (blockOf_mem hVv y₁) (mem_blockOf hVv y₁) (h ▸ mem_blockOf hVv x₁)
    · rcases hVv.edge_in_block A hA with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
      · have hx₁ : x₁ ∈ B := hAB (hxA (by simp))
        have hx₂ : x₂ ∈ B := hAB (hxA (by simp))
        rw [blockOf_eq hVv hB hx₁]
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hx₁
        · rw [mem_singleton.1 hz]; exact hx₂
      · exfalso
        have hy₁ : y₁ ∈ B := hAB (mem_compl.2 fun h => disjoint_left.1 hyA h (by simp))
        have hy₂ : y₂ ∈ B := hAB (mem_compl.2 fun h => disjoint_left.1 hyA h (by simp))
        exact hjv.1 (by rw [blockOf_eq hVv hB hy₁]; exact hy₂)
  refine ⟨u, v, fun huv => ?_, ?_, hsepu, hsepv⟩
  · -- at `u` the species `y₁`, `y₂` share a block, at `v` they do not
    subst huv
    obtain ⟨-, -, -, -, D, hD, -, -, -, -, -, hC⟩ := hsepu
    have hy₁ := hC (by simp : y₁ ∈ ({y₁, y₂} : Finset X))
    have hy₂ := hC (by simp : y₂ ∈ ({y₁, y₂} : Finset X))
    exact hjv.1 (by rw [blockOf_eq hVu hD hy₁]; exact hy₂)
  · ext P
    simp only [mem_filter, mem_insert, mem_singleton, vertices, mem_univ, true_and]
    constructor
    · rintro ⟨hV, hP⟩
      obtain ⟨a, b, hab, hsep⟩ := hP.exists_separates
      rw [s.eq_pair_of_mem hx, hyx] at hab
      rcases mem_insert.1 hab with h | h
      · -- the cherry `x₁ x₂` is split at `P`: `P = u`
        left
        have hsep' : Separates P x₁ x₂ {y₁, y₂} := by
          have hC : s.taxa \ {a, b} = {y₁, y₂} := by rw [h]; exact hyx
          rw [hC] at hsep
          have hab' : ({a, b} : Finset X) = {x₁, x₂} := h
          rcases (Finset.pair_eq_pair_iff.1 hab' : _) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hsep
          · exact hsep.symm
        obtain ⟨hPp, hPj⟩ := hsep'.joinsAt hV (by simp : y₁ ∈ ({y₁, y₂} : Finset X))
        exact JoinsAt.unique hU hPp hu hPj hju
      · -- the cherry `y₁ y₂` is split at `P`: `P = v`
        right
        have h := mem_singleton.1 h
        have hsep' : Separates P y₁ y₂ {x₁, x₂} := by
          have hC : s.taxa \ {a, b} = {x₁, x₂} := by rw [h]; exact hxy'
          rw [hC] at hsep
          rcases (Finset.pair_eq_pair_iff.1 h : _) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hsep
          · exact hsep.symm
        obtain ⟨hPp, hPj⟩ := hsep'.joinsAt hV (by simp : x₁ ∈ ({x₁, x₂} : Finset X))
        exact JoinsAt.unique hU hPp hv hPj hjv
    · rintro (rfl | rfl)
      · exact ⟨hVu, Separates.isAnchoredAtVertex (by rwa [hyx]) hx⟩
      · exact ⟨hVv, Separates.isAnchoredAtVertex (by rwa [hxy']) hy⟩

/-- A quartet tree that a tree does not induce is associated with none of its nodes. -/
theorem not_isAnchoredAtVertex_of_not_displays {T : Finset (Finset X)}
    {s : QuartetTree X} (hs : ¬ Displays T s) {P : Finset (Finset X)} (hP : P ∈ vertices T) :
    ¬ IsAnchoredAtVertex P s := fun h =>
  hs (h.displays (mem_filter.1 hP).2)

/-- The number of quartet trees associated with a tripartition with parts of sizes `a`, `b`, `c`:
two leaves from one side and one leaf from each of the other two
(Mirarab et al. 2014, Section 2; Supplement, Section 1). -/
def F (a b c : ℕ) : ℕ := a.choose 2 * b * c + a * b.choose 2 * c + a * b * c.choose 2

/-- `F(a, b, c) = abc(a + b + c - 3)/2` (Mirarab et al. 2014, Section 2; Supplement, Section 1). -/
theorem two_mul_F (a b c : ℕ) : 2 * F a b c = a * b * c * (a + b + c - 3) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [F]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [F]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [F]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hc
  have hA := Nat.two_mul_choose_two (0 + a + 1)
  have hB := Nat.two_mul_choose_two (0 + b + 1)
  have hC := Nat.two_mul_choose_two (0 + c + 1)
  have hs : 0 + a + 1 + (0 + b + 1) + (0 + c + 1) - 3 = a + b + c := by omega
  simp only [Nat.add_sub_cancel] at hA hB hC
  rw [hs]
  unfold F
  calc 2 * ((0 + a + 1).choose 2 * (0 + b + 1) * (0 + c + 1) +
        (0 + a + 1) * (0 + b + 1).choose 2 * (0 + c + 1) +
        (0 + a + 1) * (0 + b + 1) * (0 + c + 1).choose 2)
      = (2 * (0 + a + 1).choose 2) * (0 + b + 1) * (0 + c + 1) +
        (0 + a + 1) * (2 * (0 + b + 1).choose 2) * (0 + c + 1) +
        (0 + a + 1) * (0 + b + 1) * (2 * (0 + c + 1).choose 2) := by ring
    _ = _ := by rw [hA, hB, hC]; ring

omit [Fintype X] in
/-- A pair `{a, b}` and a two-element set avoiding it form a quartet tree. -/
theorem isQuartetTree_pair {a b : X} {D : Finset X} (hab : a ≠ b) (hD : #D = 2) (haD : a ∉ D)
    (hbD : b ∉ D) : IsQuartetTree ({{a, b}, D} : Finset (Finset X)) := by
  have hne : ({a, b} : Finset X) ≠ D := fun h => haD (h ▸ by simp)
  have hdj : Disjoint ({a, b} : Finset X) D := by
    refine disjoint_left.2 fun z hz hzD => ?_
    rcases mem_insert.1 hz with rfl | hz
    · exact haD hzD
    · rw [mem_singleton.1 hz] at hzD
      exact hbD hzD
  refine ⟨card_pair hne, fun E hE => ?_, fun E hE F hF hEF => ?_⟩
  · rcases mem_insert.1 hE with rfl | hE
    · exact card_pair hab
    · rw [mem_singleton.1 hE]
      exact hD
  · rcases mem_insert.1 hE with rfl | hE <;> rcases mem_insert.1 hF with rfl | hF
    · exact absurd rfl hEF
    · rw [mem_singleton.1 hF]
      exact hdj
    · rw [mem_singleton.1 hE]
      exact hdj.symm
    · rw [mem_singleton.1 hE, mem_singleton.1 hF] at hEF
      exact absurd rfl hEF

/-- The quartet trees with a cherry split between `A` and `B` and the other cherry inside `C`: one
for each choice of a species of `A`, one of `B` and two of `C`. -/
theorem card_filter_isSplitBy {A B C : Finset X} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    #(univ.filter fun s : QuartetTree X => IsSplitBy A B C s) = #A * #B * (#C).choose 2 := by
  rw [← card_powersetCard 2 C, ← card_product, ← card_product]
  symm
  have hmk : ∀ p ∈ (A ×ˢ B) ×ˢ C.powersetCard 2,
      IsQuartetTree ({{p.1.1, p.1.2}, p.2} : Finset (Finset X)) := by
    intro p hp
    simp only [mem_product, mem_powersetCard] at hp
    obtain ⟨⟨ha, hb⟩, hD, hD2⟩ := hp
    exact isQuartetTree_pair (fun h => disjoint_left.1 hAB ha (h ▸ hb)) hD2
      (fun h => disjoint_left.1 hAC ha (hD h)) (fun h => disjoint_left.1 hBC hb (hD h))
  refine card_bij (fun p hp => ⟨{{p.1.1, p.1.2}, p.2}, hmk p hp⟩) ?_ ?_ ?_
  · intro p hp
    have hp' := hp
    simp only [mem_product, mem_powersetCard] at hp'
    obtain ⟨⟨ha, hb⟩, hD, hD2⟩ := hp'
    refine mem_filter.2 ⟨mem_univ _, p.1.1, ha, p.1.2, hb, by simp, fun z hz => ?_⟩
    simp only [QuartetTree.taxa, sup_insert, sup_singleton, id, mem_sdiff, mem_union] at hz
    rcases hz with ⟨hz | hz, hzab⟩
    · exact absurd hz hzab
    · exact hD hz
  · intro p hp p' hp' h
    have hv : ({{p.1.1, p.1.2}, p.2} : Finset (Finset X)) = {{p'.1.1, p'.1.2}, p'.2} :=
      congrArg Subtype.val h
    simp only [mem_product, mem_powersetCard] at hp hp'
    obtain ⟨⟨ha, hb⟩, hD, -⟩ := hp
    obtain ⟨⟨ha', hb'⟩, hD', -⟩ := hp'
    have h1 : ({p.1.1, p.1.2} : Finset X) ∈ ({{p'.1.1, p'.1.2}, p'.2} : Finset (Finset X)) :=
      hv ▸ by simp
    rcases mem_insert.1 h1 with h1 | h1
    · have h2 : p.2 ∈ ({{p'.1.1, p'.1.2}, p'.2} : Finset (Finset X)) := hv ▸ by simp
      rcases mem_insert.1 h2 with h2 | h2
      · exfalso
        have : p'.1.1 ∈ p.2 := h2 ▸ by simp
        exact disjoint_left.1 hAC ha' (hD this)
      · rcases Finset.pair_eq_pair_iff.1 h1 with ⟨e1, e2⟩ | ⟨e1, -⟩
        · exact Prod.ext (Prod.ext e1 e2) (mem_singleton.1 h2)
        · exact absurd (e1 ▸ hb' : p.1.1 ∈ B) (disjoint_left.1 hAB ha)
    · exfalso
      have : p.1.1 ∈ p'.2 := (mem_singleton.1 h1) ▸ by simp
      exact disjoint_left.1 hAC ha (hD' this)
  · intro s hs
    obtain ⟨-, a, ha, b, hb, hab, hsub⟩ := mem_filter.1 hs
    refine ⟨((a, b), s.taxa \ {a, b}), ?_, Subtype.ext (s.eq_pair_of_mem hab).symm⟩
    simp only [mem_product, mem_powersetCard]
    exact ⟨⟨ha, hb⟩, hsub, s.card_of_mem (s.sdiff_mem hab)⟩

omit [Fintype X] in
/-- A quartet tree has its cherry inside only one part of a partition into three. -/
theorem not_isSplitBy_rotate {A B C : Finset X} (hAC : Disjoint A C) (hBC : Disjoint B C)
    {s : QuartetTree X} (h : IsSplitBy A B C s) : ¬ IsSplitBy B C A s := by
  obtain ⟨a, ha, b, hb, hab, hsub⟩ := h
  rintro ⟨b', hb', c', hc', hbc, -⟩
  rw [s.eq_pair_of_mem hab] at hbc
  rcases mem_insert.1 hbc with h | h
  · have : c' ∈ ({a, b} : Finset X) := h ▸ by simp
    rcases mem_insert.1 this with rfl | h'
    · exact disjoint_left.1 hAC ha hc'
    · rw [mem_singleton.1 h'] at hc'
      exact disjoint_left.1 hBC hb hc'
  · have : b' ∈ s.taxa \ {a, b} := (mem_singleton.1 h) ▸ by simp
    exact disjoint_left.1 hBC hb' (hsub this)

/-- The quartet trees associated with a partition into three parts `A`, `B`, `C` number
`F(|A|, |B|, |C|)`. -/
theorem card_filter_isAnchoredAt {A B C : Finset X} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    #(univ.filter fun s : QuartetTree X => IsAnchoredAt A B C s) = F #A #B #C := by
  have h1 : univ.filter (fun s : QuartetTree X => IsAnchoredAt A B C s) =
      (univ.filter (fun s => IsSplitBy A B C s) ∪ univ.filter (fun s => IsSplitBy B C A s)) ∪
        univ.filter (fun s => IsSplitBy C A B s) := by
    ext s
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_filter, mem_filter]
    simp only [mem_univ, true_and, IsAnchoredAt, or_assoc]
  have hd1 : Disjoint (univ.filter (fun s : QuartetTree X => IsSplitBy A B C s))
      (univ.filter (fun s => IsSplitBy B C A s)) :=
    disjoint_filter.2 fun s _ h => not_isSplitBy_rotate hAC hBC h
  have hd2 : Disjoint (univ.filter (fun s : QuartetTree X => IsSplitBy A B C s) ∪
      univ.filter (fun s => IsSplitBy B C A s)) (univ.filter (fun s => IsSplitBy C A B s)) := by
    refine disjoint_union_left.2 ⟨disjoint_filter.2 fun s _ h h' => ?_,
      disjoint_filter.2 fun s _ h => not_isSplitBy_rotate hAB.symm hAC.symm h⟩
    exact not_isSplitBy_rotate hBC.symm hAB h' h
  rw [h1, card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_filter_isSplitBy hAB hAC hBC,
    card_filter_isSplitBy hBC hAB.symm hAC.symm, card_filter_isSplitBy hAC.symm hBC.symm hAB]
  unfold F
  ring

/-- **The quartets of a node** (`node-count`, Mirarab et al. 2014, Section 2; Supplement, Section 1,
`F(a, b, c)`). The number of quartet trees induced by an unrooted binary tree `T` that are
associated with a node of `T` with tripartition `(A|B|C)` is
`C(a,2) b c + a C(b,2) c + a b C(c,2) = abc(a + b + c - 3)/2`, where `a`, `b`, `c` are the sizes of
`A`, `B`, `C`. The count holds for every family of sides `T` of which `{A, B, C}` is a vertex
partition, binary or not. -/
theorem node_count {T : Finset (Finset X)} {A B C : Finset X}
    (hP : ({A, B, C} : Finset (Finset X)) ∈ vertices T) (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) :
    #(univ.filter fun s : QuartetTree X => Displays T s ∧ IsAnchoredAt A B C s) = F #A #B #C ∧
      2 * F #A #B #C = #A * #B * #C * (#A + #B + #C - 3) := by
  have hV : IsVertexPartition T {A, B, C} := (mem_filter.1 hP).2
  have hdAB : Disjoint A B := hV.pairwiseDisjoint A (by simp) B (by simp) hAB
  have hdAC : Disjoint A C := hV.pairwiseDisjoint A (by simp) C (by simp) hAC
  have hdBC : Disjoint B C := hV.pairwiseDisjoint B (by simp) C (by simp) hBC
  refine ⟨?_, two_mul_F _ _ _⟩
  rw [← card_filter_isAnchoredAt hdAB hdAC hdBC]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h =>
    ⟨IsAnchoredAtVertex.displays hV ⟨A, by simp, B, by simp, C, by simp, hAB, hAC, hBC, h⟩, h⟩⟩

/-- The supplement's definition of a quartet tree mapped to a tripartition, by its leaf set alone:
"two of its leaves are in one side, and each of the other two leaves are in different sides". -/
def IsMappedByLeafSet (A B C : Finset X) (s : QuartetTree X) : Prop :=
  (#(s.taxa ∩ A) = 2 ∧ #(s.taxa ∩ B) = 1 ∧ #(s.taxa ∩ C) = 1) ∨
    (#(s.taxa ∩ A) = 1 ∧ #(s.taxa ∩ B) = 2 ∧ #(s.taxa ∩ C) = 1) ∨
    (#(s.taxa ∩ A) = 1 ∧ #(s.taxa ∩ B) = 1 ∧ #(s.taxa ∩ C) = 2)

/-- The supplement's "equivalently": for a partition of the species into three parts, a quartet
tree is mapped by its leaf set exactly when every part meets its leaves (`supp:mapped`). -/
theorem isMappedByLeafSet_iff_nonempty {A B C : Finset X} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hcov : A ∪ B ∪ C = univ) (s : QuartetTree X) :
    IsMappedByLeafSet A B C s ↔
      (s.taxa ∩ A).Nonempty ∧ (s.taxa ∩ B).Nonempty ∧ (s.taxa ∩ C).Nonempty := by
  have h1 : Disjoint (s.taxa ∩ A) (s.taxa ∩ B) := hAB.mono inter_subset_right inter_subset_right
  have h2 : Disjoint (s.taxa ∩ A ∪ s.taxa ∩ B) (s.taxa ∩ C) :=
    disjoint_union_left.2 ⟨hAC.mono inter_subset_right inter_subset_right,
      hBC.mono inter_subset_right inter_subset_right⟩
  have hsum : #(s.taxa ∩ A) + #(s.taxa ∩ B) + #(s.taxa ∩ C) = 4 := by
    rw [← card_union_of_disjoint h1, ← card_union_of_disjoint h2, ← inter_union_distrib_left,
      ← inter_union_distrib_left, hcov, inter_univ, s.card_taxa]
  simp only [IsMappedByLeafSet, ← card_pos]
  omega

/-- If a side `A` of a tree meets the four species of a quartet tree induced by the tree in two of
them, and the two other parts `B`, `C` of a partition with `A` in one each, then the quartet tree
has the cherry `A ∩ q` and its other cherry split between `B` and `C`. -/
theorem isSplitBy_of_card {T : Finset (Finset X)} (hU : IsUnrootedTree T) {A B C : Finset X}
    (hA : A ∈ T) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hcov : A ∪ B ∪ C = univ) {s : QuartetTree X} (hs : Displays T s) (h2 : #(s.taxa ∩ A) = 2)
    (hB1 : #(s.taxa ∩ B) = 1) (hC1 : #(s.taxa ∩ C) = 1) : IsSplitBy B C A s := by
  have h2' : #(A ∩ s.taxa) = 2 := by rwa [inter_comm]
  have hD : A ∩ s.taxa ∈ s.val := by
    have hd := displays_quartetOfCherry hA s.card_taxa h2'
    have e := hU.displays_unique hs hd (by simp)
    have : A ∩ s.taxa ∈ (quartetOfCherry s.taxa (A ∩ s.taxa) s.card_taxa inter_subset_right h2').val := by
      simp
    rwa [← e] at this
  obtain ⟨b, hb⟩ := card_eq_one.1 hB1
  obtain ⟨c, hc⟩ := card_eq_one.1 hC1
  have hbt : b ∈ s.taxa ∩ B := hb ▸ mem_singleton_self b
  have hct : c ∈ s.taxa ∩ C := hc ▸ mem_singleton_self c
  have hbA : b ∉ A := fun h => disjoint_left.1 hAB h (mem_inter.1 hbt).2
  have hcA : c ∉ A := fun h => disjoint_left.1 hAC h (mem_inter.1 hct).2
  have hother : s.taxa \ (A ∩ s.taxa) = {b, c} := by
    ext z
    simp only [mem_sdiff, mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, hzA⟩
      have hzA' : z ∉ A := fun h => hzA ⟨h, hz⟩
      have : z ∈ A ∪ B ∪ C := hcov ▸ mem_univ z
      rcases mem_union.1 this with h | h
      · rcases mem_union.1 h with h | h
        · exact absurd h hzA'
        · left
          have : z ∈ s.taxa ∩ B := mem_inter.2 ⟨hz, h⟩
          rw [hb] at this
          exact mem_singleton.1 this
      · right
        have : z ∈ s.taxa ∩ C := mem_inter.2 ⟨hz, h⟩
        rw [hc] at this
        exact mem_singleton.1 this
    · rintro (rfl | rfl)
      · exact ⟨(mem_inter.1 hbt).1, fun h => hbA h.1⟩
      · exact ⟨(mem_inter.1 hct).1, fun h => hcA h.1⟩
  refine ⟨b, (mem_inter.1 hbt).2, c, (mem_inter.1 hct).2, hother ▸ s.sdiff_mem hD, fun z hz => ?_⟩
  rw [← hother, mem_sdiff, mem_sdiff] at hz
  by_contra hzA
  exact hz.2 ⟨hz.1, fun h => hzA (mem_inter.1 h).1⟩

/-- **Mapped by the leaf set, at the nodes of the tree** (`supp:mapped:nodes`). For a quartet tree induced
by an unrooted binary tree `T` and a node of `T`, the supplement's definition by the leaf set and
the association of Lemma 1 agree. -/
theorem isMappedByLeafSet_iff {T : Finset (Finset X)} (hT : IsBinaryTree T) {A B C : Finset X}
    (hP : ({A, B, C} : Finset (Finset X)) ∈ vertices T) (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) {s : QuartetTree X} (hs : Displays T s) :
    IsMappedByLeafSet A B C s ↔ IsAnchoredAt A B C s := by
  have hU := hT.isUnrootedTree
  have hV : IsVertexPartition T {A, B, C} := (mem_filter.1 hP).2
  have hdAB : Disjoint A B := hV.pairwiseDisjoint A (by simp) B (by simp) hAB
  have hdAC : Disjoint A C := hV.pairwiseDisjoint A (by simp) C (by simp) hAC
  have hdBC : Disjoint B C := hV.pairwiseDisjoint B (by simp) C (by simp) hBC
  have hcov : A ∪ B ∪ C = univ := by
    have := hV.cover
    simpa [sup_insert, sup_singleton, union_assoc] using this
  constructor
  · rintro (⟨h2, h1, h1'⟩ | ⟨h1, h2, h1'⟩ | ⟨h1, h1', h2⟩)
    · exact Or.inr (Or.inl (isSplitBy_of_card hU (hV.mem A (by simp)) hdAB hdAC hcov hs h2 h1 h1'))
    · refine Or.inr (Or.inr ?_)
      exact isSplitBy_of_card hU (hV.mem B (by simp)) hdBC hdAB.symm
        (by rw [← hcov]; ext; simp; tauto) hs h2 h1' h1
    · refine Or.inl ?_
      exact isSplitBy_of_card hU (hV.mem C (by simp)) hdAC.symm hdBC.symm
        (by rw [← hcov]; ext; simp; tauto) hs h2 h1 h1'
  · intro h
    rw [isMappedByLeafSet_iff_nonempty hdAB hdAC hdBC hcov]
    have key : ∀ {D E G : Finset X}, IsSplitBy D E G s →
        (s.taxa ∩ D).Nonempty ∧ (s.taxa ∩ E).Nonempty ∧ (s.taxa ∩ G).Nonempty := by
      intro D E G ⟨a, ha, b, hb, hab, hsub⟩
      obtain ⟨z, hz⟩ : (s.taxa \ {a, b}).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (s.subset_taxa hab), s.card_taxa, s.card_of_mem hab]
        norm_num
      exact ⟨⟨a, mem_inter.2 ⟨s.subset_taxa hab (by simp), ha⟩⟩,
        ⟨b, mem_inter.2 ⟨s.subset_taxa hab (by simp), hb⟩⟩,
        ⟨z, mem_inter.2 ⟨(mem_sdiff.1 hz).1, hsub hz⟩⟩⟩
    rcases h with h | h | h
    · exact key h
    · obtain ⟨h1, h2, h3⟩ := key h
      exact ⟨h3, h1, h2⟩
    · obtain ⟨h1, h2, h3⟩ := key h
      exact ⟨h2, h3, h1⟩

/-- **The two nodes of a quartet** (`two-nodes`, Mirarab et al. 2014, Section 2). For an unrooted
binary tree `T` and four leaves, the subtree connecting them has exactly two nodes of degree
greater than two, the nodes of `T` at which all three sides meet the four leaves; the quartet tree
that `T` induces on the four leaves is associated with this pair of nodes. -/
theorem two_nodes {T : Finset (Finset X)} (hT : IsBinaryTree T) {q : Finset X} (hq : #q = 4) :
    #((vertices T).filter fun P => ∀ B ∈ P, (B ∩ q).Nonempty) = 2 ∧
      ∀ s ∈ treesOn q, Displays T s →
        (vertices T).filter (fun P => ∀ B ∈ P, (B ∩ q).Nonempty) =
          (vertices T).filter fun P => IsAnchoredAtVertex P s := by
  have hchar : ∀ s ∈ treesOn q, Displays T s →
      (vertices T).filter (fun P => ∀ B ∈ P, (B ∩ q).Nonempty) =
        (vertices T).filter fun P => IsAnchoredAtVertex P s := by
    intro s hs hd
    have ht : s.taxa = q := mem_treesOn.1 hs
    ext P
    simp only [mem_filter]
    refine and_congr_right fun hP => ?_
    have hV : IsVertexPartition T P := (mem_filter.1 hP).2
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.1 (card_eq_three_of_mem_vertices hT hP)
    have hdAB : Disjoint A B := hV.pairwiseDisjoint A (by simp) B (by simp) hAB
    have hdAC : Disjoint A C := hV.pairwiseDisjoint A (by simp) C (by simp) hAC
    have hdBC : Disjoint B C := hV.pairwiseDisjoint B (by simp) C (by simp) hBC
    have hcov : A ∪ B ∪ C = univ := by
      have := hV.cover
      simpa [sup_insert, sup_singleton, union_assoc] using this
    constructor
    · intro hall
      have hm : IsMappedByLeafSet A B C s := by
        rw [isMappedByLeafSet_iff_nonempty hdAB hdAC hdBC hcov, ht, inter_comm q A,
          inter_comm q B, inter_comm q C]
        exact ⟨hall A (by simp), hall B (by simp), hall C (by simp)⟩
      exact ⟨A, by simp, B, by simp, C, by simp, hAB, hAC, hBC,
        (isMappedByLeafSet_iff hT hP hAB hAC hBC hd).1 hm⟩
    · intro hanc E hE
      obtain ⟨a, b, hab, A', hA', B', hB', D', hD', h1, h2, h3, ha, hb, hC⟩ := hanc.exists_separates
      have hsub : ({A', B', D'} : Finset (Finset X)) ⊆ {A, B, C} := by
        intro F hF
        simp only [mem_insert, mem_singleton] at hF
        rcases hF with rfl | rfl | rfl <;> assumption
      have hcard : #({A', B', D'} : Finset (Finset X)) = 3 := card_eq_three.2 ⟨A', B', D', h1, h2, h3, rfl⟩
      have heq := eq_of_subset_of_card_le hsub (by rw [hcard]; exact card_le_three)
      rw [← heq] at hE
      simp only [mem_insert, mem_singleton] at hE
      have habq : ({a, b} : Finset X) ⊆ q := ht ▸ s.subset_taxa hab
      rcases hE with rfl | rfl | rfl
      · exact ⟨a, mem_inter.2 ⟨ha, habq (by simp)⟩⟩
      · exact ⟨b, mem_inter.2 ⟨hb, habq (by simp)⟩⟩
      · obtain ⟨z, hz⟩ : (s.taxa \ {a, b}).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset (s.subset_taxa hab), s.card_taxa, s.card_of_mem hab]
          norm_num
        exact ⟨z, mem_inter.2 ⟨hC hz, ht ▸ (mem_sdiff.1 hz).1⟩⟩
  obtain ⟨s, hs, hd⟩ := hT.exists_displays hq
  refine ⟨?_, hchar⟩
  rw [hchar s hs hd]
  obtain ⟨P, Q, hPQ, hP2, hQ2, hdj, -⟩ := s.exists_eq_pair
  obtain ⟨x₁, x₂, -, rfl⟩ := card_eq_two.1 hP2
  obtain ⟨y₁, y₂, -, rfl⟩ := card_eq_two.1 hQ2
  have hne : ({x₁, x₂} : Finset X) ≠ {y₁, y₂} := fun h => by
    rw [h] at hdj
    simp at hdj
  obtain ⟨u, v, huv, hf, -, -⟩ := lemma1 hT.isUnrootedTree hd (by rw [hPQ]; simp) (by rw [hPQ]; simp) hne
  rw [hf, card_pair huv]

/-- **Mapped by the leaf set, in general** (`supp:mapped:counterexample`). The supplement's
definition by the leaf set differs from the association of Lemma 1 for a quartet tree that the
tree of the node does not induce: `ac|bd` is mapped by its leaf set to the tripartition
`({a, b}|{c}|{d})` of the tree `ab|cd`, but it is not associated with that tripartition, and the tree
`ab|cd`, whose node it is, does not induce it. -/
theorem isMappedByLeafSet_not_isAnchoredAt :
    ∃ s : QuartetTree (Fin 4), IsMappedByLeafSet {0, 1} {2} {3} s ∧ ¬ IsAnchoredAt {0, 1} {2} {3} s ∧
      ¬ Displays ({{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}} :
        Finset (Finset (Fin 4))) s ∧
      ({{0, 1}, {2}, {3}} : Finset (Finset (Fin 4))) ∈
        vertices ({{0, 1}, {2, 3}, {0}, {1, 2, 3}, {1}, {0, 2, 3}, {2}, {0, 1, 3}, {3}, {0, 1, 2}} :
          Finset (Finset (Fin 4))) := by
  refine ⟨⟨{{0, 2}, {1, 3}}, by unfold IsQuartetTree; decide⟩, ?_, ?_, ?_, ?_⟩
  · unfold IsMappedByLeafSet QuartetTree.taxa
    decide
  · unfold IsAnchoredAt IsSplitBy QuartetTree.taxa
    decide
  · unfold Displays QuartetTree.taxa
    decide
  · simp only [vertices, mem_filter, mem_univ, true_and]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

end Astral
