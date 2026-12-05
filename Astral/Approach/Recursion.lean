module

public import Astral.Approach.Weights

/-!
# The meaning of the recursion

Mirarab et al. 2014, Section 2, and its supplement, Section 1 ("Support of quartet tree `q` for tree
`T_A`", "Computing `C(A)`", "Dynamic Programming Algorithm"). The recursion is
`C(A) = max_{A' ⊂ A; A', A - A' ∈ X*} (C(A') + C(A - A') + W(A'|A - A'|S - A))`, with
`C({x}) = 0` and `W = 0` when `A = S` (`Phylogenetics.astralValue`). `C(A)` is the total support of
the best rooted tree `T_A` on `A`, where a quartet tree `q` of the gene trees contributes `0` if it
conflicts with `T_A` or meets `A` in at most one leaf, and otherwise `1` or `2`, the number of nodes
of `T_A` it maps to (`m(q, T_A)`). Each quartet tree of a binary tree maps to two of its nodes, so
`C(S)` is twice the best MQSST score.

## Conventions

* A rooted binary tree `T_A` on `A` with clusters in `X*` is `Phylogenetics.IsBinaryClusterTree`; its
  nodes are its clusters, and the tripartition of the node `U` is formed by its two children and
  the complement `S - U`, the rest of the species (`Phylogenetics.IsAnchorOf`).
* The supplement defines `C(A)` as a maximum over all rooted binary trees on `A`; the recursion
  computes the maximum over those with clusters in `X*` (`astralValue_eq_sup_nodeCount`). With all
  clusters allowed the two agree (`astralValue_eq_sup_nodeCount` with `𝒞 = univ`).
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `m(q, T_A)`: the number of nodes of the rooted tree `R` to which the quartet tree `s` maps. -/
def nodeCount (R : Finset (Finset X)) (s : QuartetTree X) : ℕ :=
  #(R.filter fun U => IsAnchorOf R U s)

/-- The quartet tree `s` conflicts with the rooted tree `R`: no tree that contains `R` as a subtree
induces it. -/
def ConflictsWith (R : Finset (Finset X)) (s : QuartetTree X) : Prop :=
  ¬ ∃ H, IsHierarchy H ∧ R ⊆ H ∧ Displays (unroot H) s

/-- A rooted tree `R` on part of the species, completed into a hierarchy on all of them by the root
and the singletons. -/
def completion (R : Finset (Finset X)) : Finset (Finset X) :=
  insert univ (R ∪ univ.image fun x => ({x} : Finset X))

/-- A binary rooted tree on `A` completes to a hierarchy on all the species. -/
theorem isHierarchy_completion {𝒞 : Finset (Finset X)} {A : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 A R) : IsHierarchy (completion R) := by
  have hne : ∀ U ∈ R, U.Nonempty := hR.nonempty
  have hlam := hR.laminar
  refine ⟨mem_insert_self _ _, fun x => mem_insert_of_mem (mem_union_right _
    (mem_image_of_mem _ (mem_univ x))), fun U hU => ?_, fun U hU V hV => ?_⟩
  · rcases mem_insert.1 hU with rfl | hU
    · obtain ⟨x, -⟩ := hne A hR.self_mem
      exact ⟨x, mem_univ x⟩
    · rcases mem_union.1 hU with hU | hU
      · exact hne U hU
      · obtain ⟨x, -, rfl⟩ := mem_image.1 hU
        exact singleton_nonempty x
  · have single : ∀ (x : X) (W : Finset X), {x} ⊆ W ∨ W ⊆ {x} ∨ Disjoint {x} W := fun x W => by
      by_cases hx : x ∈ W
      · exact Or.inl (singleton_subset_iff.2 hx)
      · exact Or.inr (Or.inr (disjoint_singleton_left.2 hx))
    rcases mem_insert.1 hU with rfl | hU
    · exact Or.inr (Or.inl (subset_univ V))
    rcases mem_insert.1 hV with rfl | hV
    · exact Or.inl (subset_univ U)
    rcases mem_union.1 hU with hU | hU <;> rcases mem_union.1 hV with hV | hV
    · exact hlam U hU V hV
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hV
      rcases single y U with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hU
      exact single x V
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hU
      exact single x V

/-- At a node of `R`, the completion has the same children as `R`. -/
theorem childClusters_completion {𝒞 : Finset (Finset X)} {A : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 A R) {U : Finset X} (hU : U ∈ R) :
    childClusters (completion R) U = childClusters R U := by
  have inR : ∀ {B : Finset X}, B ∈ completion R → B ⊂ U → B ∈ R := fun {B} hB hBU => by
    rcases mem_insert.1 hB with rfl | hB
    · exact absurd hBU (not_ssubset_of_subset (subset_univ U))
    rcases mem_union.1 hB with hB | hB
    · exact hB
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hB
      exact hR.singleton_mem x (hR.subset U hU (hBU.subset (mem_singleton_self x)))
  have sub : R ⊆ completion R := fun B hB => mem_insert_of_mem (mem_union_left _ hB)
  ext B
  simp only [mem_childClusters]
  constructor
  · rintro ⟨hB, hBU, hmax⟩
    exact ⟨inR hB hBU, hBU, fun C hC => hmax C (sub hC)⟩
  · rintro ⟨hB, hBU, hmax⟩
    exact ⟨sub hB, hBU, fun C hC hBC hCU => hmax C (inR hC hCU) hBC hCU⟩

/-- At most two nodes of a hierarchy are anchors of a quartet tree: one for each cherry. -/
theorem card_filter_isAnchorOf_le {H : Finset (Finset X)} (hH : IsHierarchy H)
    (s : QuartetTree X) : #(H.filter fun U => IsAnchorOf H U s) ≤ 2 := by
  obtain ⟨P, Q, hs, -, -, -, -⟩ := s.exists_eq_pair
  have hsub : H.filter (fun U => IsAnchorOf H U s) ⊆
      H.filter (fun U => IsCherryAnchor H U P (s.taxa \ P)) ∪
        H.filter (fun U => IsCherryAnchor H U Q (s.taxa \ Q)) := by
    intro U hU
    obtain ⟨hUH, h⟩ := mem_filter.1 hU
    obtain ⟨P', hP', hc⟩ := isAnchorOf_iff.1 h
    rw [hs] at hP'
    rcases mem_insert.1 hP' with rfl | h'
    · exact mem_union_left _ (mem_filter.2 ⟨hUH, hc⟩)
    · rw [mem_singleton.1 h'] at hc
      exact mem_union_right _ (mem_filter.2 ⟨hUH, hc⟩)
  have hle : ∀ {P'}, P' ∈ s.val →
      #(H.filter fun U => IsCherryAnchor H U P' (s.taxa \ P')) ≤ 1 := fun {P'} hP' => by
    have hQne : (s.taxa \ P').Nonempty := by
      rw [← card_pos, s.card_of_mem (s.sdiff_mem hP')]
      norm_num
    exact card_le_one.2 fun U hU V hV => IsCherryAnchor.unique hH hQne (mem_filter.1 hU).2
      (mem_filter.1 hV).2 (mem_filter.1 hU).1 (mem_filter.1 hV).1
  calc #(H.filter fun U => IsAnchorOf H U s)
      ≤ #(H.filter (fun U => IsCherryAnchor H U P (s.taxa \ P)) ∪
          H.filter (fun U => IsCherryAnchor H U Q (s.taxa \ Q))) := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (hle (hs ▸ by simp)) (hle (hs ▸ by simp))

/-- A quartet tree anchored at a node of a hierarchy is displayed by its unrooted tree. -/
theorem displays_of_isAnchorOf {H : Finset (Finset X)} (hH : IsHierarchy H) {U : Finset X}
    (hU : U ∈ H) {s : QuartetTree X} (h : IsAnchorOf H U s) : Displays (unroot H) s := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hne, h⟩ := h
  have hd := hH.disjoint_of_mem_childClusters hA₁ hA₂ hne
  have hA₁U := (mem_childClusters.1 hA₁).2.1.subset
  have hA₂U := (mem_childClusters.1 hA₂).2.1.subset
  -- a side `D` of the tree that meets the four species in a cherry
  have side : ∀ {D : Finset X}, D ∈ H → ∀ {a b : X}, ({a, b} : Finset X) ∈ s.val →
      s.taxa \ {a, b} ⊆ D → a ∉ D → b ∉ D → Displays (unroot H) s := by
    intro D hD a b hab hsub ha hb
    have hDu : D ≠ univ := fun e => ha (e ▸ mem_univ a)
    refine ⟨D, mem_unroot.2 (Or.inl ⟨hD, hDu⟩), ?_⟩
    have : D ∩ s.taxa = s.taxa \ {a, b} := by
      ext z
      simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hzD, hz⟩
        exact ⟨hz, by rintro (rfl | rfl) <;> contradiction⟩
      · rintro ⟨hz, hzab⟩
        exact ⟨hsub (mem_sdiff.2 ⟨hz, by simpa using hzab⟩), hz⟩
    rw [this]
    exact s.sdiff_mem hab
  rcases h with ⟨a, ha, b, hb, hab, hsub⟩ | ⟨a, ha, b, hb, hab, hsub⟩ | ⟨a, ha, b, hb, hab, hsub⟩
  · -- the cherry `a b` is split between the children: the other lies outside `U`
    refine ⟨Uᶜ, ?_, ?_⟩
    · have hUu : U ≠ univ := by
        intro e
        obtain ⟨z, hz⟩ : (s.taxa \ {a, b}).Nonempty := by
          rw [← card_pos, s.card_of_mem (s.sdiff_mem hab)]
          norm_num
        exact mem_compl.1 (hsub hz) (e ▸ mem_univ z)
      exact mem_unroot.2 (Or.inr ⟨by rwa [compl_compl], by rw [compl_compl]; exact hUu⟩)
    · have : Uᶜ ∩ s.taxa = s.taxa \ {a, b} := by
        ext z
        simp only [mem_inter, mem_compl, mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hzU, hz⟩
          refine ⟨hz, ?_⟩
          rintro (rfl | rfl)
          · exact hzU (hA₁U ha)
          · exact hzU (hA₂U hb)
        · rintro ⟨hz, hzab⟩
          exact ⟨mem_compl.1 (hsub (mem_sdiff.2 ⟨hz, by simpa using hzab⟩)), hz⟩
      rw [this]
      exact s.sdiff_mem hab
  · -- `a ∈ A₂`, `b` outside `U`: the other cherry lies in `A₁`
    exact side (mem_childClusters.1 hA₁).1 hab hsub (disjoint_right.1 hd ha)
      (fun hbA => mem_compl.1 hb (hA₁U hbA))
  · -- `a` outside `U`, `b ∈ A₁`: the other cherry lies in `A₂`
    exact side (mem_childClusters.1 hA₂).1 hab hsub (fun haA => mem_compl.1 ha (hA₂U haA))
      (disjoint_left.1 hd hb)

/-- **The contribution of a quartet tree** (`C-meaning`, Mirarab et al. 2014, Section 2; Supplement,
Section 1, `m(q, T_A)`). For a rooted binary tree `T_A` on `A`, a quartet tree maps to at most two
nodes of `T_A`; to none if it conflicts with `T_A` or meets `A` in at most one leaf; and otherwise
to one or two. -/
theorem nodeCount_spec {𝒞 : Finset (Finset X)} {A : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 A R) (s : QuartetTree X) :
    nodeCount R s ≤ 2 ∧
      ((#(s.taxa ∩ A) ≤ 1 ∨ ConflictsWith R s) → nodeCount R s = 0) ∧
      (¬ (#(s.taxa ∩ A) ≤ 1 ∨ ConflictsWith R s) → nodeCount R s = 1 ∨ nodeCount R s = 2) := by
  have hH := isHierarchy_completion hR
  have hRH : R ⊆ completion R := fun B hB => mem_insert_of_mem (mem_union_left _ hB)
  have hanc : ∀ U ∈ R, IsAnchorOf R U s ↔ IsAnchorOf (completion R) U s := fun U hU => by
    unfold IsAnchorOf
    rw [childClusters_completion hR hU]
  have hcount : nodeCount R s = #(R.filter fun U => IsAnchorOf (completion R) U s) := by
    unfold nodeCount
    congr 1
    exact filter_congr fun U hU => hanc U hU
  have hle : nodeCount R s ≤ 2 := by
    rw [hcount]
    exact (card_le_card (filter_subset_filter _ hRH)).trans (card_filter_isAnchorOf_le hH s)
  -- an anchor in `R` has two species of the quartet tree in two children, inside `A`, and makes
  -- the quartet tree displayed by the completion
  have zero : (#(s.taxa ∩ A) ≤ 1 ∨ ConflictsWith R s) → nodeCount R s = 0 := by
    intro h
    rw [hcount, card_eq_zero, filter_eq_empty_iff]
    intro U hU hUa
    rcases h with h | h
    · obtain ⟨A₁, hA₁, A₂, hA₂, hne, ha⟩ := hUa
      have hd := hH.disjoint_of_mem_childClusters hA₁ hA₂ hne
      have hA₁U := (mem_childClusters.1 hA₁).2.1.subset
      have hA₂U := (mem_childClusters.1 hA₂).2.1.subset
      obtain ⟨-, ⟨x, hx⟩, ⟨y, hy⟩, -⟩ := (isAnchoredAt_iff hd
        (disjoint_left.2 fun z hz hzc => mem_compl.1 hzc (hA₁U hz))
        (disjoint_left.2 fun z hz hzc => mem_compl.1 hzc (hA₂U hz)) s).1 ha
      have hxy : x ≠ y := fun e => disjoint_left.1 hd (mem_inter.1 hx).2 (e ▸ (mem_inter.1 hy).2)
      have hUA := hR.subset U hU
      have : ({x, y} : Finset X) ⊆ s.taxa ∩ A := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact mem_inter.2 ⟨(mem_inter.1 hx).1, hUA (hA₁U (mem_inter.1 hx).2)⟩
        · rw [mem_singleton.1 hz]
          exact mem_inter.2 ⟨(mem_inter.1 hy).1, hUA (hA₂U (mem_inter.1 hy).2)⟩
      have := card_le_card this
      rw [card_pair hxy] at this
      omega
    · exact h ⟨completion R, hH, hRH, displays_of_isAnchorOf hH (hRH hU) hUa⟩
  refine ⟨hle, zero, fun h => ?_⟩
  push Not at h
  obtain ⟨h2, hnc⟩ := h
  simp only [ConflictsWith, not_not] at hnc
  obtain ⟨H, hHh, hRH', hdisp⟩ := hnc
  -- a least cluster of `R` with two species of the quartet tree is an anchor
  obtain ⟨U, hU, hmin⟩ := (R.filter fun U => 2 ≤ #(s.taxa ∩ U)).exists_min_image card
    ⟨A, mem_filter.2 ⟨hR.self_mem, by omega⟩⟩
  obtain ⟨hUR, hU2⟩ := mem_filter.1 hU
  have hUcard : 2 ≤ #U := hU2.trans (card_le_card inter_subset_right)
  obtain ⟨U₁, U₂, hne, hch⟩ := card_eq_two.1 (hR.binary U hUR hUcard)
  have hcov := hH.sup_childClusters hUcard
  rw [childClusters_completion hR hUR, hch] at hcov
  simp only [sup_insert, sup_singleton, id] at hcov
  have hU₁ : U₁ ∈ childClusters R U := hch ▸ mem_insert_self _ _
  have hU₂ : U₂ ∈ childClusters R U := hch ▸ by simp
  have hd : Disjoint U₁ U₂ := hH.disjoint_of_mem_childClusters
    (by rw [childClusters_completion hR hUR]; exact hU₁)
    (by rw [childClusters_completion hR hUR]; exact hU₂) hne
  have small : ∀ {V : Finset X}, V ∈ childClusters R U → #(s.taxa ∩ V) ≤ 1 := fun {V} hV => by
    by_contra hc
    have hVU := (mem_childClusters.1 hV).2.1
    have := hmin V (mem_filter.2 ⟨(mem_childClusters.1 hV).1, by omega⟩)
    exact absurd (card_lt_card hVU) (not_lt.2 this)
  have h₁ := small hU₁
  have h₂ := small hU₂
  have hsplit : s.taxa ∩ U = s.taxa ∩ U₁ ∪ s.taxa ∩ U₂ := by
    rw [← inter_union_distrib_left, hcov]
  have hcard : #(s.taxa ∩ U) = #(s.taxa ∩ U₁) + #(s.taxa ∩ U₂) := by
    rw [hsplit, card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)]
  obtain ⟨x, hx⟩ := card_eq_one.1 (show #(s.taxa ∩ U₁) = 1 by omega)
  obtain ⟨y, hy⟩ := card_eq_one.1 (show #(s.taxa ∩ U₂) = 1 by omega)
  have hxU₁ : x ∈ s.taxa ∩ U₁ := hx ▸ mem_singleton_self x
  have hyU₂ : y ∈ s.taxa ∩ U₂ := hy ▸ mem_singleton_self y
  have hxy : x ≠ y := fun e => disjoint_left.1 hd (mem_inter.1 hxU₁).2 (e ▸ (mem_inter.1 hyU₂).2)
  have hUq : U ∩ s.taxa = {x, y} := by
    rw [inter_comm, hsplit, hx, hy]
    rfl
  have hUu : U ≠ univ := by
    intro e
    have : #(U ∩ s.taxa) = 4 := by rw [e, univ_inter, s.card_taxa]
    rw [hUq, card_pair hxy] at this
    omega
  -- the tree containing `R` displays the quartet tree with the cherry `x y`
  have hcherry : ({x, y} : Finset X) ∈ s.val := by
    have h2' : #(U ∩ s.taxa) = 2 := by rw [hUq, card_pair hxy]
    have hd' := displays_quartetOfCherry (mem_unroot.2 (Or.inl ⟨hRH' hUR, hUu⟩)) s.card_taxa h2'
    have e := IsUnrootedTree.displays_unique (⟨H, hHh, rfl⟩ : IsUnrootedTree (unroot H)) hdisp hd'
      (by simp)
    have : U ∩ s.taxa ∈ (quartetOfCherry s.taxa (U ∩ s.taxa) s.card_taxa inter_subset_right h2').val := by
      simp
    rw [← e, hUq] at this
    exact this
  have hanchor : IsAnchorOf R U s := by
    refine ⟨U₁, hU₁, U₂, hU₂, hne, Or.inl ⟨x, (mem_inter.1 hxU₁).2, y, (mem_inter.1 hyU₂).2,
      hcherry, fun z hz => mem_compl.2 fun hzU => ?_⟩⟩
    obtain ⟨hzt, hzxy⟩ := mem_sdiff.1 hz
    have : z ∈ U ∩ s.taxa := mem_inter.2 ⟨hzU, hzt⟩
    rw [hUq] at this
    exact hzxy this
  have hpos : 1 ≤ nodeCount R s := card_pos.2 ⟨U, mem_filter.2 ⟨hUR, hanchor⟩⟩
  omega

/-- The total support of a rooted tree, `∑_q c(q, T_A) = ∑_q m(q, T_A) · weight(q)`, is the sum of
the weights of the tripartitions of its nodes. -/
theorem treeWeight_eq_sum_nodeCount (w : QuartetTree X → ℝ) (R : Finset (Finset X)) :
    treeWeight w R = ∑ s, (nodeCount R s : ℝ) * w s := by
  unfold treeWeight nodeWeight nodeCount
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- **What the recursion computes** (`C-meaning`, `supp:C-def`). If `A` has a rooted binary tree with
clusters in `X*`, then `C(A)` is the largest total support `∑_q m(q, T_A) · weight(q)` of such a
tree. -/
theorem astralValue_eq_sup_nodeCount (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X))
    {A : Finset X} (h : ∃ R, IsBinaryClusterTree 𝒞 A R) :
    (∃ R, IsBinaryClusterTree 𝒞 A R ∧
        astralValue w 𝒞 A = ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ)) ∧
      ∀ R, IsBinaryClusterTree 𝒞 A R →
        ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 A := by
  obtain ⟨hR, hval, hmax⟩ := astralValue_eq_max w 𝒞 h
  refine ⟨⟨_, hR, by rw [hval, treeWeight_eq_sum_nodeCount]⟩, fun R hR' => ?_⟩
  rw [hval, ← treeWeight_eq_sum_nodeCount]
  exact_mod_cast hmax R hR'

/-- **The total support at a split** (`supp:total-support`, Mirarab et al. 2014, Supplement,
Section 1). The total support of a rooted tree on `A` whose root has the children `A'` and
`A - A'` is the total support of its two subtrees plus the weight `W(A'|A - A'|S - A)` of the
quartet trees that map to its root. -/
theorem total_support (w : QuartetTree X → ℝ) {𝒞 : Finset (Finset X)} {A A' : Finset X}
    {R₁ R₂ : Finset (Finset X)} (hA' : A' ∈ astralSplits 𝒞 A) (h₁ : IsBinaryClusterTree 𝒞 A' R₁)
    (h₂ : IsBinaryClusterTree 𝒞 (A \ A') R₂) :
    ∑ s, (nodeCount (insert A (R₁ ∪ R₂)) s : ℝ) * w s =
      ∑ s, (nodeCount R₁ s : ℝ) * w s + ∑ s, (nodeCount R₂ s : ℝ) * w s +
        tripartitionWeight w A' (A \ A') Aᶜ := by
  obtain ⟨-, hne, hA'A, -⟩ := mem_filter.1 hA'
  have hd : Disjoint A' (A \ A') := disjoint_sdiff
  have hw := IsBinaryClusterTree.treeWeight_node w h₁ h₂ hd
  rw [union_sdiff_of_subset hA'A.subset] at hw
  rw [← treeWeight_eq_sum_nodeCount, ← treeWeight_eq_sum_nodeCount, ← treeWeight_eq_sum_nodeCount,
    hw]

/-- **The root** (`supp:root`, Mirarab et al. 2014, Section 2; Supplement, Section 1). There is no
tripartition at the root: `W(A|S - A|∅) = 0`, so that `C(S) = max_{S' ⊂ S} [C(S') + C(S - S')]`. -/
theorem astralValue_univ (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X))
    (hX : Fintype.card X ≠ 1) :
    (∀ A : Finset X, tripartitionWeight w A (univ \ A) (univ : Finset X)ᶜ = 0) ∧
      astralValue w 𝒞 univ =
        (astralSplits 𝒞 univ).attach.sup fun A =>
          astralValue w 𝒞 A.1 + astralValue w 𝒞 (univ \ A.1) := by
  have hW : ∀ A : Finset X, tripartitionWeight w A (univ \ A) (univ : Finset X)ᶜ = 0 := fun A => by
    rw [compl_univ]
    exact tripartitionWeight_empty w _ _
  refine ⟨hW, ?_⟩
  rw [astralValue_of_card_ne_one w 𝒞 (by rwa [card_univ]),
    Finset.sup_attach (astralSplits 𝒞 univ)
      (fun A => astralValue w 𝒞 A + astralValue w 𝒞 (univ \ A))]
  exact Finset.sup_congr rfl fun A _ => by rw [hW, WithBot.coe_zero, add_zero]

/-- **The final score** (`final-score`, Mirarab et al. 2014, Section 2; Supplement, Section 1). Each
quartet tree induced by a binary tree maps to exactly two of its nodes, so the dynamic program
counts each quartet tree twice: the tree that backtracking produces has score `C(S)/2`. -/
theorem final_score {w : QuartetTree X → ℝ} {𝒞 : Finset (Finset X)} {R : Finset (Finset X)}
    (h : IsTraceback w 𝒞 univ R) :
    astralValue w 𝒞 univ = ((2 * quartetSupport w (unroot R) : ℝ) : WithBot ℝ) := by
  obtain ⟨hR, hval⟩ := h.spec
  rw [hval, hR.two_mul_quartetSupport w]

/-- **The best MQSST score is half of `C(S)`** (`supp:half`, Mirarab et al. 2014, Supplement,
Section 1). -/
theorem mqsst_score_eq_half {k : ℕ} {𝒯 : Fin k → Finset (Finset X)}
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) {T : Finset (Finset X)}
    (hT : IsMQSSTOptimal 𝒯 𝒳 T) :
    astralValue (geneWeight 𝒯) (sides 𝒳) univ = ((2 * score 𝒯 T : ℝ) : WithBot ℝ) := by
  have hsub : T ⊆ sides 𝒳 := (drawsFrom_iff_subset_sides h𝒳).1 hT.drawsFrom
  have hne := astralValue_univ_ne_bot (w := geneWeight 𝒯) hT.isBinaryTree hsub
  have hopt := (isTraceback_astralTrace (geneWeight 𝒯) (sides 𝒳) hne).isAstralOptimal
    fun A hA => compl_mem_sides h𝒳 hA
  have h1 := hopt.le T hT.isBinaryTree hsub
  have h2 := hT.le _ hopt.isBinaryTree ((drawsFrom_iff_subset_sides h𝒳).2 hopt.subset)
  rw [hopt.value]
  unfold score at h2 ⊢
  congr 2
  linarith

end Astral
