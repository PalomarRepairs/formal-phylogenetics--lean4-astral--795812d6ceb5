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
* The nodes of a rooted binary tree on all the species, other than the root, are the nodes of its
  unrooted tree, with the same tripartitions (`card_filter_isAnchorOf_erase`). Lemma 1, on unrooted
  trees, so gives the two nodes of a rooted tree to which a quartet tree maps
  (`card_filter_isAnchorOf_erase_eq`); a rooted tree on part of the species is a subtree of a binary
  tree on all of them (`exists_binary_extension`).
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

/-- In a family `H` that contains `R`, a node `U` of `R` has the same children as in `R` when the
clusters of `H` properly inside `U` are clusters of `R`. -/
theorem childClusters_eq_of_subset {R H : Finset (Finset X)} (hRH : R ⊆ H) {U : Finset X}
    (h : ∀ B ∈ H, B ⊂ U → B ∈ R) : childClusters H U = childClusters R U := by
  ext B
  simp only [mem_childClusters]
  constructor
  · rintro ⟨hB, hBU, hmax⟩
    exact ⟨h B hB hBU, hBU, fun C hC => hmax C (hRH hC)⟩
  · rintro ⟨hB, hBU, hmax⟩
    exact ⟨hRH hB, hBU, fun C hC hBC hCU => hmax C (h C hC hCU) hBC hCU⟩

omit [Fintype X] in
/-- A binary rooted tree with clusters in `𝒞` has its clusters in every family containing `𝒞`. -/
theorem isBinaryClusterTree_mono {𝒞 𝒞' : Finset (Finset X)} (h𝒞 : 𝒞 ⊆ 𝒞') {A : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 A R) : IsBinaryClusterTree 𝒞' A R := by
  induction h with
  | leaf x => exact .leaf x
  | node hA hB hAB _ _ ihA ihB => exact .node (h𝒞 hA) (h𝒞 hB) hAB ihA ihB

omit [Fintype X] in
/-- A nonempty set `C` has a binary rooted tree with clusters in `𝒞` when `𝒞` holds the nonempty
proper subsets of `C`: a caterpillar, splitting off one species at a time. -/
theorem exists_isBinaryClusterTree {𝒞 : Finset (Finset X)} {C : Finset X} (hC : C.Nonempty)
    (h𝒞 : ∀ D : Finset X, D.Nonempty → D ⊂ C → D ∈ 𝒞) : ∃ R, IsBinaryClusterTree 𝒞 C R := by
  have key : ∀ n, ∀ C : Finset X, #C = n → C.Nonempty →
      (∀ D : Finset X, D.Nonempty → D ⊂ C → D ∈ 𝒞) → ∃ R, IsBinaryClusterTree 𝒞 C R := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro C hn hne h𝒞
      obtain ⟨x, hx⟩ := hne
      by_cases h1 : #C = 1
      · obtain ⟨y, rfl⟩ := card_eq_one.1 h1
        exact ⟨_, .leaf y⟩
      · have h2 : 2 ≤ #C := by have := card_pos.2 ⟨x, hx⟩; omega
        have hB : (C.erase x).Nonempty := by
          rw [← card_pos, card_erase_of_mem hx]
          omega
        have hBC : C.erase x ⊂ C := erase_ssubset hx
        obtain ⟨RB, hRB⟩ := ih _ (by rw [← hn, card_erase_of_mem hx]; omega) (C.erase x) rfl hB
          fun D hD hDB => h𝒞 D hD (hDB.trans hBC)
        have hxC : ({x} : Finset X) ⊂ C :=
          Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 hx, fun e => h1 (by rw [← e, card_singleton])⟩
        have hnode := IsBinaryClusterTree.node (h𝒞 _ (singleton_nonempty x) hxC) (h𝒞 _ hB hBC)
          (disjoint_singleton_left.2 (notMem_erase x C)) (.leaf x) hRB
        rw [show ({x} : Finset X) ∪ C.erase x = C from insert_erase hx] at hnode
        exact ⟨_, hnode⟩
  exact key _ C rfl hC h𝒞

/-- A binary rooted tree `R` on part of the species extends to a binary rooted tree on all of them,
in which the nodes of `R` keep their children: join `R` at the root with a binary tree on the other
species. -/
theorem exists_binary_extension {𝒞 : Finset (Finset X)} {A : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 A R) :
    ∃ H, IsHierarchy H ∧ (∀ B ∈ H, 2 ≤ #B → #(childClusters H B) = 2) ∧ R ⊆ H ∧
      ∀ U ∈ R, childClusters H U = childClusters R U := by
  have hR' := isBinaryClusterTree_mono (subset_univ 𝒞) hR
  by_cases hA : A = univ
  · subst hA
    exact ⟨R, hR'.isHierarchy, hR'.binary, Subset.rfl, fun _ _ => rfl⟩
  · have hAc : Aᶜ.Nonempty := by
      obtain ⟨x, -, hx⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ A, hA⟩)
      exact ⟨x, mem_compl.2 hx⟩
    obtain ⟨R', hR'c⟩ := exists_isBinaryClusterTree (𝒞 := univ) hAc fun D _ _ => mem_univ D
    have hnode := IsBinaryClusterTree.node (mem_univ A) (mem_univ Aᶜ) disjoint_compl_right hR' hR'c
    rw [union_compl] at hnode
    have hsub : R ⊆ insert univ (R ∪ R') := fun B hB => mem_insert_of_mem (mem_union_left _ hB)
    refine ⟨_, hnode.isHierarchy, hnode.binary, hsub, fun U hU =>
      childClusters_eq_of_subset hsub fun B hB hBU => ?_⟩
    rcases mem_insert.1 hB with rfl | hB
    · exact absurd hBU (not_ssubset_of_subset (subset_univ U))
    rcases mem_union.1 hB with hB | hB
    · exact hB
    · -- the clusters of `R'` lie outside `A`, the nodes of `R` inside it
      obtain ⟨x, hx⟩ := hR'c.nonempty B hB
      exact absurd (hR.subset U hU (hBU.subset hx)) (mem_compl.1 (hR'c.subset B hB hx))

/-! ### The nodes of a rooted tree and the nodes of its unrooted tree

The node `U` of a hierarchy, other than the root, with children `U₁` and `U₂`, is the node of the
unrooted tree with tripartition `(U₁|U₂|S - U)`. Lemma 1, on unrooted trees, so counts the nodes of
a rooted tree to which a quartet tree maps. -/

omit [Fintype X] in
/-- No quartet tree maps to a tripartition with an empty part. -/
theorem not_isAnchoredAt_empty (A B : Finset X) (s : QuartetTree X) : ¬ IsAnchoredAt A B ∅ s := by
  rintro (⟨a, -, b, -, hab, hsub⟩ | ⟨-, -, c, hc, -⟩ | ⟨c, hc, -⟩)
  · have h := card_le_card hsub
    rw [card_empty, s.card_of_mem (s.sdiff_mem hab)] at h
    omega
  · simp at hc
  · simp at hc

/-- At a node `U` of a hierarchy with two children, a quartet tree maps to `U` exactly when it maps
to the node with partition `{U₁, U₂, S - U}`. -/
theorem isAnchorOf_iff_isAnchoredAtVertex {H : Finset (Finset X)} (hH : IsHierarchy H)
    {U : Finset X} (h2 : #(childClusters H U) = 2) (s : QuartetTree X) :
    IsAnchorOf H U s ↔ IsAnchoredAtVertex (insert Uᶜ (childClusters H U)) s := by
  have hcU : ∀ {D}, D ∈ childClusters H U → D ≠ Uᶜ := fun {D} hD e => by
    obtain ⟨x, hx⟩ := hH.2.2.1 D (mem_childClusters.1 hD).1
    have hxU := (mem_childClusters.1 hD).2.1.subset hx
    rw [e] at hx
    exact mem_compl.1 hx hxU
  constructor
  · rintro ⟨A₁, hA₁, A₂, hA₂, hne, h⟩
    exact ⟨A₁, mem_insert_of_mem hA₁, A₂, mem_insert_of_mem hA₂, Uᶜ, mem_insert_self _ _, hne,
      hcU hA₁, hcU hA₂, h⟩
  · rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC, h⟩
    -- of three distinct parts, one is `S - U`: `U` has two children
    have three : A ∈ childClusters H U → B ∈ childClusters H U → C ∈ childClusters H U → False := by
      intro hA' hB' hC'
      have hsub : ({A, B, C} : Finset (Finset X)) ⊆ childClusters H U := by
        intro D hD
        simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl <;> assumption
      have := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hAB, hAC]), card_pair hBC, h2] at this
      omega
    rcases mem_insert.1 hA with rfl | hA'
    · exact ⟨B, (mem_insert.1 hB).resolve_left (Ne.symm hAB), C,
        (mem_insert.1 hC).resolve_left (Ne.symm hAC), hBC, (isAnchoredAt_rotate _ _ _ _).1 h⟩
    rcases mem_insert.1 hB with rfl | hB'
    · exact ⟨C, (mem_insert.1 hC).resolve_left (Ne.symm hBC), A, hA', Ne.symm hAC,
        ((isAnchoredAt_rotate _ _ _ _).trans (isAnchoredAt_rotate _ _ _ _)).1 h⟩
    rcases mem_insert.1 hC with rfl | hC'
    · exact ⟨A, hA', B, hB', hAB, h⟩
    · exact (three hA' hB' hC').elim

/-- Each node of the unrooted tree of a binary hierarchy is a node `K` of the hierarchy, other than
the root, with the partition formed by the children of `K` and its complement. -/
theorem exists_eq_insert_compl {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ #A → #(childClusters H A) = 2) {P : Finset (Finset X)}
    (hP : IsVertexPartition (unroot H) P) :
    ∃ K ∈ H, K ≠ univ ∧ 2 ≤ #K ∧ P = insert Kᶜ (childClusters H K) := by
  have hU : IsUnrootedTree (unroot H) := ⟨H, hH, rfl⟩
  have hne : ∀ D ∈ P, D.Nonempty := fun D hD => hU.nonempty_of_mem (hP.mem D hD)
  -- two blocks that meet are equal
  have heq : ∀ {D E : Finset X}, D ∈ P → E ∈ P → ∀ {x : X}, x ∈ D → x ∈ E → D = E :=
    fun {D E} hD hE x hxD hxE => by
      by_contra h
      exact disjoint_left.1 (hP.pairwiseDisjoint _ hD _ hE h) hxD hxE
  have hnu : ∀ {D}, D ∈ P → D ≠ univ := fun {D} hD e => by
    obtain ⟨E, hE, hED, -⟩ := TreeMetric.exists_block_ne hP D D
    obtain ⟨x, hx⟩ := hne E hE
    exact hED (heq hE hD hx (e ▸ mem_univ x))
  -- a block `B` whose complement is a cluster, the other blocks being clusters
  obtain ⟨B, hB, hBc, hrest⟩ : ∃ B ∈ P, Bᶜ ∈ H ∧ ∀ D ∈ P, D ≠ B → D ∈ H := by
    by_cases hall : ∀ D ∈ P, D ∈ H
    · -- the root has two children; the block containing one of them is that child
      have h2 : 2 ≤ #(univ : Finset X) := by
        obtain ⟨E₁, hE₁, -, -⟩ := TreeMetric.exists_block_ne hP ∅ ∅
        obtain ⟨E₂, hE₂, hE₂₁, -⟩ := TreeMetric.exists_block_ne hP E₁ E₁
        obtain ⟨x, hx⟩ := hne E₁ hE₁
        obtain ⟨y, hy⟩ := hne E₂ hE₂
        have hxy : x ≠ y := fun e => hE₂₁ (heq hE₂ hE₁ hy (e ▸ hx))
        have := card_le_card (subset_univ {x, y})
        rwa [card_pair hxy] at this
      obtain ⟨L, M, hLM, hch⟩ := card_eq_two.1 (hbin univ hH.1 h2)
      have hL : L ∈ childClusters H univ := hch ▸ mem_insert_self _ _
      have hM : M ∈ childClusters H univ := hch ▸ by simp
      have hcov := hH.sup_childClusters h2
      rw [hch] at hcov
      simp only [sup_insert, sup_singleton, id] at hcov
      have hd := hH.disjoint_of_mem_childClusters hL hM hLM
      have hMc : Lᶜ = M := by
        ext x
        rw [mem_compl]
        constructor
        · intro hx
          have : x ∈ L ∪ M := by rw [show L ∪ M = univ from hcov]; exact mem_univ x
          exact (mem_union.1 this).resolve_left hx
        · exact fun hx hxL => disjoint_left.1 hd hxL hx
      -- a child of the root inside a block is that block
      have child : ∀ {C E : Finset X}, C ∈ childClusters H univ → E ∈ P → C ⊆ E → E = C := by
        intro C E hC hE hCE
        obtain ⟨-, -, hmax⟩ := mem_childClusters.1 hC
        by_contra hne'
        exact hmax E (hall E hE) (Finset.ssubset_iff_subset_ne.2 ⟨hCE, Ne.symm hne'⟩)
          (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ E, hnu hE⟩)
      have hLu : L ≠ univ := (mem_childClusters.1 hL).2.1.ne
      rcases hP.edge_in_block L (mem_unroot.2 (Or.inl ⟨(mem_childClusters.1 hL).1, hLu⟩)) with
        ⟨E, hE, hLE⟩ | ⟨E, hE, hLE⟩
      · have := child hL hE hLE
        subst this
        exact ⟨E, hE, hMc ▸ (mem_childClusters.1 hM).1, fun D hD _ => hall D hD⟩
      · rw [hMc] at hLE
        have := child hM hE hLE
        subst this
        refine ⟨E, hE, ?_, fun D hD _ => hall D hD⟩
        rw [← hMc, compl_compl]
        exact (mem_childClusters.1 hL).1
    · push Not at hall
      obtain ⟨B, hB, hBH⟩ := hall
      have hBc : Bᶜ ∈ H := by
        rcases mem_unroot.1 (hP.mem B hB) with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hBH
        · exact h
      refine ⟨B, hB, hBc, fun D hD hDB => ?_⟩
      by_contra hDH
      have hDc : Dᶜ ∈ H := by
        rcases mem_unroot.1 (hP.mem D hD) with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hDH
        · exact h
      -- `Bᶜ` and `Dᶜ` both contain a third block, and neither contains the other
      obtain ⟨E, hE, hEB, hED⟩ := TreeMetric.exists_block_ne hP B D
      obtain ⟨x, hx⟩ := hne E hE
      have hxB : x ∈ Bᶜ := mem_compl.2 fun h => hEB (heq hE hB hx h)
      have hxD : x ∈ Dᶜ := mem_compl.2 fun h => hED (heq hE hD hx h)
      obtain ⟨y, hy⟩ := hne B hB
      obtain ⟨z, hz⟩ := hne D hD
      rcases hH.2.2.2 _ hBc _ hDc with h | h | h
      · -- `Bᶜ ⊆ Dᶜ`: the species of `D` lie in `B`
        have : z ∈ B := by
          by_contra hzB
          exact mem_compl.1 (h (mem_compl.2 hzB)) hz
        exact hDB (heq hD hB hz this)
      · have : y ∈ D := by
          by_contra hyD
          exact mem_compl.1 (h (mem_compl.2 hyD)) hy
        exact hDB (heq hD hB this hy)
      · exact disjoint_left.1 h hxB hxD
  -- two blocks other than `B`, inside `Bᶜ`
  have hin : ∀ {D}, D ∈ P → D ≠ B → D ⊆ Bᶜ := fun {D} hD hDB x hx =>
    mem_compl.2 fun hxB => hDB (heq hD hB hx hxB)
  have hssub : ∀ {D}, D ∈ P → D ≠ B → D ⊂ Bᶜ := fun {D} hD hDB => by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hin hD hDB, fun e => ?_⟩
    obtain ⟨E, hE, hEB, hED⟩ := TreeMetric.exists_block_ne hP B D
    obtain ⟨x, hx⟩ := hne E hE
    have hx' : x ∈ D := e ▸ hin hE hEB hx
    exact hED (heq hE hD hx hx')
  have hK2 : 2 ≤ #Bᶜ := by
    obtain ⟨E₁, hE₁, hE₁B, -⟩ := TreeMetric.exists_block_ne hP B B
    obtain ⟨E₂, hE₂, hE₂B, hE₂₁⟩ := TreeMetric.exists_block_ne hP B E₁
    obtain ⟨x, hx⟩ := hne E₁ hE₁
    obtain ⟨y, hy⟩ := hne E₂ hE₂
    have hxy : x ≠ y := fun e => hE₂₁ (heq hE₂ hE₁ hy (e ▸ hx))
    have hsub : ({x, y} : Finset X) ⊆ Bᶜ := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact hin hE₁ hE₁B hx
      · rw [mem_singleton.1 hz]
        exact hin hE₂ hE₂B hy
    have := card_le_card hsub
    rwa [card_pair hxy] at this
  have hKu : Bᶜ ≠ univ := fun e => by
    obtain ⟨y, hy⟩ := hne B hB
    exact mem_compl.1 (e ▸ mem_univ y) hy
  refine ⟨Bᶜ, hBc, hKu, hK2, ?_⟩
  rw [compl_compl]
  ext D
  rw [mem_insert, mem_childClusters]
  constructor
  · intro hD
    by_cases hDB : D = B
    · exact Or.inl hDB
    · refine Or.inr ⟨hrest D hD hDB, hssub hD hDB, fun F hF hDF hFK => ?_⟩
      have hFu : F ≠ univ := fun e => not_ssubset_of_subset (subset_univ Bᶜ) (e ▸ hFK)
      rcases hP.edge_in_block F (mem_unroot.2 (Or.inl ⟨hF, hFu⟩)) with ⟨E, hE, hFE⟩ | ⟨E, hE, hFE⟩
      · -- `D ⊂ F ⊆ E`: then `E = D`
        obtain ⟨x, hx⟩ := hne D hD
        have e := heq hD hE hx (hFE (hDF.subset hx))
        rw [← e] at hFE
        exact not_subset_of_ssubset hDF hFE
      · -- `B ⊆ Fᶜ ⊆ E`: then `E = B`, and `Bᶜ ⊆ F`
        obtain ⟨y, hy⟩ := hne B hB
        have hyF : y ∈ Fᶜ := mem_compl.2 fun h => mem_compl.1 (hFK.subset h) hy
        rw [heq hE hB (hFE hyF) hy] at hFE
        exact not_subset_of_ssubset hFK fun z hz => by
          by_contra hzF
          exact mem_compl.1 hz (hFE (mem_compl.2 hzF))
  · rintro (rfl | ⟨hDH, hDK, hmax⟩)
    · exact hB
    · have hDu : D ≠ univ := fun e => not_ssubset_of_subset (subset_univ Bᶜ) (e ▸ hDK)
      rcases hP.edge_in_block D (mem_unroot.2 (Or.inl ⟨hDH, hDu⟩)) with ⟨E, hE, hDE⟩ | ⟨E, hE, hDE⟩
      · have hEB : E ≠ B := by
          rintro rfl
          obtain ⟨x, hx⟩ := hH.2.2.1 D hDH
          exact mem_compl.1 (hDK.subset hx) (hDE hx)
        by_cases hDE' : D = E
        · exact hDE' ▸ hE
        · exact absurd (hssub hE hEB)
            (hmax E (hrest E hE hEB) (Finset.ssubset_iff_subset_ne.2 ⟨hDE, hDE'⟩))
      · -- `B ⊆ Dᶜ ⊆ E`: then `E = B`, and `Bᶜ ⊆ D`
        obtain ⟨y, hy⟩ := hne B hB
        have hyD : y ∈ Dᶜ := mem_compl.2 fun h => mem_compl.1 (hDK.subset h) hy
        rw [heq hE hB (hDE hyD) hy] at hDE
        exact absurd (fun z hz => by
          by_contra hzD
          exact mem_compl.1 hz (hDE (mem_compl.2 hzD))) (not_subset_of_ssubset hDK)

/-- On a binary hierarchy, a quartet tree maps to as many nodes other than the root as nodes of the
unrooted tree. -/
theorem card_filter_isAnchorOf_erase {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ #A → #(childClusters H A) = 2) (s : QuartetTree X) :
    #((H.erase univ).filter fun U => IsAnchorOf H U s) =
      #((vertices (unroot H)).filter fun P => IsAnchoredAtVertex P s) := by
  -- a node to which a quartet tree maps has two children, so two species
  have h2 : ∀ {U}, IsAnchorOf H U s → 2 ≤ #U := by
    rintro U ⟨A₁, hA₁, A₂, hA₂, hne, -⟩
    obtain ⟨x, hx⟩ := hH.2.2.1 A₁ (mem_childClusters.1 hA₁).1
    obtain ⟨y, hy⟩ := hH.2.2.1 A₂ (mem_childClusters.1 hA₂).1
    have hxy : x ≠ y := fun e =>
      disjoint_left.1 (hH.disjoint_of_mem_childClusters hA₁ hA₂ hne) hx (e ▸ hy)
    have hsub : ({x, y} : Finset X) ⊆ U := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact (mem_childClusters.1 hA₁).2.1.subset hx
      · rw [mem_singleton.1 hz]
        exact (mem_childClusters.1 hA₂).2.1.subset hy
    have := card_le_card hsub
    rwa [card_pair hxy] at this
  refine card_bij (fun U _ => insert Uᶜ (childClusters H U)) ?_ ?_ ?_
  · intro U hU
    obtain ⟨hU', ha⟩ := mem_filter.1 hU
    obtain ⟨hUu, hUH⟩ := mem_erase.1 hU'
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,
      hH.isVertexPartition_insert_compl hUH hUu (h2 ha)⟩,
      (isAnchorOf_iff_isAnchoredAtVertex hH (hbin U hUH (h2 ha)) s).1 ha⟩
  · -- a node is determined by its partition
    intro U hU V hV e
    obtain ⟨hUu, hUH⟩ := mem_erase.1 (mem_filter.1 hU).1
    obtain ⟨hVu, hVH⟩ := mem_erase.1 (mem_filter.1 hV).1
    have hUc : Uᶜ ∈ insert Vᶜ (childClusters H V) := e ▸ mem_insert_self _ _
    have hVc : Vᶜ ∈ insert Uᶜ (childClusters H U) := e.symm ▸ mem_insert_self _ _
    rcases mem_insert.1 hUc with h | h
    · exact compl_injective h
    rcases mem_insert.1 hVc with h' | h'
    · exact (compl_injective h').symm
    -- `Uᶜ ⊂ V` and `Vᶜ ⊂ U` cannot both hold for two clusters other than the root
    have hUV := (mem_childClusters.1 h).2.1
    have hVU := (mem_childClusters.1 h').2.1
    exfalso
    rcases hH.2.2.2 U hUH V hVH with hs | hs | hs
    · refine hVu (eq_univ_iff_forall.2 fun x => ?_)
      by_cases hx : x ∈ U
      · exact hs hx
      · exact hUV.subset (mem_compl.2 hx)
    · refine hUu (eq_univ_iff_forall.2 fun x => ?_)
      by_cases hx : x ∈ V
      · exact hs hx
      · exact hVU.subset (mem_compl.2 hx)
    · have hVsub : V ⊆ Uᶜ := fun x hx => mem_compl.2 fun hxU => disjoint_left.1 hs hxU hx
      exact ssubset_irrefl V (Finset.ssubset_of_subset_of_ssubset hVsub hUV)
  · intro P hP
    obtain ⟨hPv, ha⟩ := mem_filter.1 hP
    obtain ⟨K, hK, hKu, hK2, rfl⟩ := exists_eq_insert_compl hH hbin (mem_filter.1 hPv).2
    exact ⟨K, mem_filter.2 ⟨mem_erase.2 ⟨hKu, hK⟩,
      (isAnchorOf_iff_isAnchoredAtVertex hH (hbin K hK hK2) s).2 ha⟩, rfl⟩

/-- **Each quartet tree maps to two nodes** (Mirarab et al. 2014, Supplement, Section 1: "each
quartet tree in each unrooted gene tree can be mapped uniquely to exactly two nodes", the consequence
of Lemma 1, on a rooted binary tree). A quartet tree induced by a binary hierarchy maps to exactly two
of its nodes other than the root, and any other quartet tree to none. -/
theorem card_filter_isAnchorOf_erase_eq {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ #A → #(childClusters H A) = 2) (s : QuartetTree X) :
    #((H.erase univ).filter fun U => IsAnchorOf H U s) = if Displays (unroot H) s then 2 else 0 := by
  have hT : IsBinaryTree (unroot H) := ⟨H, hH, rfl, hbin⟩
  rw [card_filter_isAnchorOf_erase hH hbin s]
  split_ifs with hs
  · obtain ⟨P, Q, hsv, hP, hQ, hd, -⟩ := s.exists_eq_pair
    obtain ⟨x₁, x₂, -, rfl⟩ := card_eq_two.1 hP
    obtain ⟨y₁, y₂, -, rfl⟩ := card_eq_two.1 hQ
    have hPQ : ({x₁, x₂} : Finset X) ≠ {y₁, y₂} := fun e =>
      disjoint_left.1 hd (mem_insert_self x₁ _) (e ▸ mem_insert_self x₁ _)
    obtain ⟨u, v, huv, he, -, -⟩ := lemma1 hT.isUnrootedTree hs (by rw [hsv]; simp) (by rw [hsv]; simp) hPQ
    rw [he, card_pair huv]
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun P hP => not_isAnchoredAtVertex_of_not_displays hs hP

/-- At most two nodes of a hierarchy, binary or not, are anchors of a quartet tree: one for each
cherry. This argument stays on the rooted tree, as `Phylogenetics.IsHierarchy.card_filter_isAnchorOf`
does, and gives the bound of `nodeCount_spec` without Lemma 1. -/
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
to one or two. The bound is Lemma 1, on a binary tree on all the species that contains `T_A`. -/
theorem nodeCount_spec {𝒞 : Finset (Finset X)} {A : Finset X} {R : Finset (Finset X)}
    (hR : IsBinaryClusterTree 𝒞 A R) (s : QuartetTree X) :
    nodeCount R s ≤ 2 ∧
      ((#(s.taxa ∩ A) ≤ 1 ∨ ConflictsWith R s) → nodeCount R s = 0) ∧
      (¬ (#(s.taxa ∩ A) ≤ 1 ∨ ConflictsWith R s) → nodeCount R s = 1 ∨ nodeCount R s = 2) := by
  obtain ⟨Hx, hH, hbin, hRH, hext⟩ := exists_binary_extension hR
  have hanc : ∀ U ∈ R, IsAnchorOf R U s ↔ IsAnchorOf Hx U s := fun U hU => by
    unfold IsAnchorOf
    rw [hext U hU]
  have hcount : nodeCount R s = #(R.filter fun U => IsAnchorOf Hx U s) := by
    unfold nodeCount
    congr 1
    exact filter_congr fun U hU => hanc U hU
  -- at most two nodes: by Lemma 1, on the unrooted tree of `Hx`; the root has no tripartition
  have hle : nodeCount R s ≤ 2 := by
    rw [hcount]
    have hsub : R.filter (fun U => IsAnchorOf Hx U s) ⊆
        (Hx.erase univ).filter fun U => IsAnchorOf Hx U s := by
      intro U hU
      obtain ⟨hUR, ha⟩ := mem_filter.1 hU
      refine mem_filter.2 ⟨mem_erase.2 ⟨?_, hRH hUR⟩, ha⟩
      rintro rfl
      obtain ⟨A₁, -, A₂, -, -, h⟩ := ha
      rw [compl_univ] at h
      exact not_isAnchoredAt_empty A₁ A₂ s h
    refine (card_le_card hsub).trans ?_
    rw [card_filter_isAnchorOf_erase_eq hH hbin s]
    split_ifs <;> omega
  -- an anchor in `R` has two species of the quartet tree in two children, inside `A`, and makes
  -- the quartet tree displayed by the extension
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
    · exact h ⟨Hx, hH, hRH, displays_of_isAnchorOf hH (hRH hU) hUa⟩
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
  rw [hext U hUR, hch] at hcov
  simp only [sup_insert, sup_singleton, id] at hcov
  have hU₁ : U₁ ∈ childClusters R U := hch ▸ mem_insert_self _ _
  have hU₂ : U₂ ∈ childClusters R U := hch ▸ by simp
  have hd : Disjoint U₁ U₂ := hH.disjoint_of_mem_childClusters
    (by rw [hext U hUR]; exact hU₁)
    (by rw [hext U hUR]; exact hU₂) hne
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

/-- **What the recursion computes** (`C-meaning`, `supp:C-def`, Mirarab et al. 2014, Section 2;
Supplement, Section 1, "Computing `C(A)`"). If `A` has a rooted binary tree with clusters in `X*`,
then `C(A)` is the largest total support `∑_q m(q, T_A) · weight(q)` of such a tree, and a tree that
backtracking produces attains it: at each split, the total support is that of the two subtrees plus
the weight of the root's tripartition (`total_support`). -/
theorem astralValue_eq_sup_nodeCount (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X))
    {A : Finset X} (h : ∃ R, IsBinaryClusterTree 𝒞 A R) :
    (∃ R, IsBinaryClusterTree 𝒞 A R ∧
        astralValue w 𝒞 A = ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ)) ∧
      ∀ R, IsBinaryClusterTree 𝒞 A R →
        ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 A := by
  -- a leaf: no node has two children
  have leaf : ∀ x : X, ∑ s, (nodeCount {{x}} s : ℝ) * w s = 0 := fun x => by
    rw [← treeWeight_eq_sum_nodeCount, IsBinaryClusterTree.treeWeight_leaf]
  -- every tree has total support at most `C(A)`
  have bound : ∀ {A R}, IsBinaryClusterTree 𝒞 A R →
      ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 A := by
    intro A R hR
    induction hR with
    | leaf x =>
      rw [leaf x, astralValue_of_card_eq_one w 𝒞 (card_singleton x)]
      exact le_rfl
    | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
      have hAne := hRA.nonempty A hRA.self_mem
      have hBne := hRB.nonempty B hRB.self_mem
      have hcard : #(A ∪ B) ≠ 1 := by
        rw [card_union_of_disjoint hAB]
        have h1 := card_pos.2 hAne
        have h2 := card_pos.2 hBne
        omega
      have hAT : A ⊂ A ∪ B := by
        obtain ⟨x, hx⟩ := hBne
        exact (ssubset_iff_of_subset subset_union_left).2
          ⟨x, mem_union_right _ hx, fun hxA => disjoint_left.1 hAB hxA hx⟩
      have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
      have hmem : A ∈ astralSplits 𝒞 (A ∪ B) := mem_filter.2 ⟨hA, hAne, hAT, by rwa [hsd]⟩
      have ht := total_support w hmem hRA (by rw [hsd]; exact hRB)
      rw [hsd] at ht
      rw [ht, astralValue_of_card_ne_one w 𝒞 hcard]
      refine le_trans ?_ (le_sup hmem)
      simp only [hsd]
      rw [WithBot.coe_add, WithBot.coe_add]
      exact add_le_add (add_le_add ihA ihB) le_rfl
  -- a tree that backtracking produces has total support `C(A)`
  have attained : ∀ {A R}, IsTraceback w 𝒞 A R →
      astralValue w 𝒞 A = ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) := by
    intro A R hR
    induction hR with
    | leaf x =>
      rw [leaf x, astralValue_of_card_eq_one w 𝒞 (card_singleton x)]
      rfl
    | @node C A' R₁ R₂ hA h₁ h₂ ih₁ ih₂ =>
      obtain ⟨hsplit, hval⟩ := mem_filter.1 hA
      rw [total_support w hsplit h₁.spec.1 h₂.spec.1, hval, ih₁, ih₂, WithBot.coe_add,
        WithBot.coe_add]
  have htr := isTraceback_astralTrace w 𝒞 (astralValue_ne_bot_iff.2 h)
  exact ⟨⟨_, htr.spec.1, attained htr⟩, fun R hR => bound hR⟩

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

/-- **The final score** (`final-score`, Mirarab et al. 2014, Section 2; Supplement, Section 1). A
rooted binary tree on all the species has no tripartition at its root (`supp:root`), and by Lemma 1
each quartet tree that it induces maps to exactly two of its other nodes: its total support is twice
its score. So the dynamic program counts each quartet tree twice, and the tree that backtracking
produces has score `C(S)/2`. -/
theorem final_score (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) :
    (∀ R, IsBinaryClusterTree 𝒞 univ R →
      ∑ s, (nodeCount R s : ℝ) * w s = 2 * quartetSupport w (unroot R)) ∧
    ∀ R, IsTraceback w 𝒞 univ R →
      astralValue w 𝒞 univ = ((2 * quartetSupport w (unroot R) : ℝ) : WithBot ℝ) := by
  have total : ∀ R, IsBinaryClusterTree 𝒞 univ R →
      ∑ s, (nodeCount R s : ℝ) * w s = 2 * quartetSupport w (unroot R) := by
    intro R hR
    have hH := hR.isHierarchy
    have hbin := hR.binary
    -- the root contributes nothing
    have hroot : nodeWeight w R univ = 0 := by
      by_cases hX : Fintype.card X = 1
      · -- one species: no quartet tree
        have : IsEmpty (QuartetTree X) := ⟨fun s => by
          have := card_le_univ s.taxa
          rw [s.card_taxa, hX] at this
          omega⟩
        unfold nodeWeight
        rw [univ_eq_empty, sum_empty]
      · have h2 : 2 ≤ #(univ : Finset X) := by
          obtain ⟨x, -⟩ := hR.nonempty univ hR.self_mem
          have := card_pos.2 ⟨x, mem_univ x⟩
          rw [card_univ] at this ⊢
          omega
        obtain ⟨L, M, hLM, hch⟩ := card_eq_two.1 (hbin univ hR.self_mem h2)
        have hL : L ∈ childClusters R univ := hch ▸ mem_insert_self _ _
        have hM : M ∈ childClusters R univ := hch ▸ by simp
        have hcov := hH.sup_childClusters h2
        rw [hch] at hcov
        simp only [sup_insert, sup_singleton, id] at hcov
        have hMe : M = univ \ L := by
          rw [← show L ∪ M = univ from hcov,
            union_sdiff_cancel_left (hH.disjoint_of_mem_childClusters hL hM hLM)]
        rw [nodeWeight_eq_tripartitionWeight w hLM hch, hMe]
        exact (astralValue_univ w 𝒞 hX).1 L
    -- the other nodes, by Lemma 1: two for each quartet tree of `unroot R`
    have hsum : ∑ U ∈ R.erase univ, nodeWeight w R U =
        ∑ s, (#((R.erase univ).filter fun U => IsAnchorOf R U s) : ℝ) * w s := by
      unfold nodeWeight
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [← treeWeight_eq_sum_nodeCount]
    unfold treeWeight
    rw [← add_sum_erase R (nodeWeight w R) hR.self_mem, hroot, zero_add, hsum]
    unfold quartetSupport
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [card_filter_isAnchorOf_erase_eq hH hbin s]
    split_ifs <;> simp
  refine ⟨total, fun R h => ?_⟩
  obtain ⟨hR, hval⟩ := h.spec
  rw [hval, treeWeight_eq_sum_nodeCount, total R hR]

/-- **The best MQSST score is half of `C(S)`** (`supp:half`, Mirarab et al. 2014, Supplement,
Section 1). Each rooted binary tree on all the species has total support twice its score
(`final_score`), and `C(S)` is the largest total support (`astralValue_eq_sup_nodeCount`). -/
theorem mqsst_score_eq_half {k : ℕ} {𝒯 : Fin k → Finset (Finset X)}
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) {T : Finset (Finset X)}
    (hT : IsMQSSTOptimal 𝒯 𝒳 T) :
    astralValue (geneWeight 𝒯) (sides 𝒳) univ = ((2 * score 𝒯 T : ℝ) : WithBot ℝ) := by
  have hsub : T ⊆ sides 𝒳 := (drawsFrom_iff_subset_sides h𝒳).1 hT.drawsFrom
  obtain ⟨H, hH, rfl⟩ := hT.isBinaryTree.exists_isBinaryClusterTree hsub
  have htot := (final_score (geneWeight 𝒯) (sides 𝒳)).1
  obtain ⟨⟨R, hR, hval⟩, hmax⟩ := astralValue_eq_sup_nodeCount (geneWeight 𝒯) (sides 𝒳) ⟨H, hH⟩
  rw [htot R hR] at hval
  have h1 := hmax H hH
  rw [htot H hH, hval] at h1
  have h1' : 2 * quartetSupport (geneWeight 𝒯) (unroot H) ≤
      2 * quartetSupport (geneWeight 𝒯) (unroot R) := by exact_mod_cast h1
  have h2 := hT.le _ hR.isBinaryTree_unroot
    ((drawsFrom_iff_subset_sides h𝒳).2 (hR.unroot_subset fun A hA => compl_mem_sides h𝒳 hA))
  rw [hval]
  unfold score at h2 ⊢
  congr 1
  linarith

end Astral
