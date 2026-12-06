module

public import Phylogenetics.Tree.AstralDP
public import Phylogenetics.Tree.Metric

/-!
# The trees of Lafond and Scornavacca's reduction

M. Lafond, C. Scornavacca, *On the Weighted Quartet Consensus problem*, Theor. Comput. Sci. 769
(2019) 1–17, Section 3. From an instance of Cyclic Ordering on `n` elements, the reduction builds
`(W, Z)`-augmented caterpillars `(W|x₁|…|xₙ|Z)`: a path whose nodes carry the elements, in some
order, and whose two ends carry, besides, rooted binary trees `W` and `Z` on many leaves.

## Conventions

* The leaves are `Leaf n N = Fin n ⊕ Fin N ⊕ Fin N`: the elements (`sp x`), and the leaves of `W`
  (`wl i`) and of `Z` (`zl j`). The source allows any topology for `W` and `Z`; here both are
  rooted caterpillars.
* An augmented caterpillar is given by the positions of the elements, an injective map
  `pos : Fin n → ℕ`. It is the unrooted tree of the binary rooted tree `hier pos` that joins, at the
  root, the rooted caterpillar on the leaves of `W` followed by the elements in the order of their
  positions, and the rooted caterpillar on the leaves of `Z` (`catClusters`, `rank`).
-/

@[expose] public noncomputable section

namespace External.LafondScornavacca2019

open Finset Phylogenetics

section Caterpillar

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rooted caterpillar on the finite set `A`, with its leaves in the order of the ranks `r`:
the clusters of the leaves of rank at most that of some leaf, and the singletons. -/
def catClusters (A : Finset α) (r : α → ℕ) : Finset (Finset α) :=
  A.image (fun a => A.filter fun b => r b ≤ r a) ∪ A.image singleton

omit [Fintype α] in
theorem mem_catClusters {A : Finset α} {r : α → ℕ} {D : Finset α} :
    D ∈ catClusters A r ↔ (∃ a ∈ A, A.filter (fun b => r b ≤ r a) = D) ∨ ∃ a ∈ A, {a} = D := by
  simp only [catClusters, mem_union, mem_image]

omit [Fintype α] in
theorem subset_of_mem_catClusters {A : Finset α} {r : α → ℕ} {D : Finset α}
    (hD : D ∈ catClusters A r) : D ⊆ A := by
  rcases mem_catClusters.1 hD with ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
  · exact filter_subset _ _
  · exact singleton_subset_iff.2 ha

omit [Fintype α] in
/-- The rooted caterpillar depends only on the ranks of its leaves. -/
theorem catClusters_congr {A : Finset α} {r r' : α → ℕ} (h : ∀ a ∈ A, r a = r' a) :
    catClusters A r = catClusters A r' := by
  unfold catClusters
  congr 1
  refine image_congr fun a ha => ?_
  exact filter_congr fun b hb => by rw [h b hb, h a ha]

/-- The rooted caterpillar on a nonempty set with distinct ranks is a binary rooted tree. -/
theorem isBinaryClusterTree_catClusters {A : Finset α} (hA : A.Nonempty) {r : α → ℕ}
    (hr : Set.InjOn r A) : IsBinaryClusterTree univ A (catClusters A r) := by
  have key : ∀ k, ∀ A : Finset α, #A = k → A.Nonempty → Set.InjOn r A →
      IsBinaryClusterTree univ A (catClusters A r) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro A hk hA hr
      obtain ⟨a, ha, hmax⟩ := A.exists_max_image r hA
      by_cases h1 : A = {a}
      · subst h1
        have : catClusters {a} r = {{a}} := by
          ext D
          rw [mem_catClusters, mem_singleton]
          constructor
          · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) <;> rw [mem_singleton.1 hb]
            · rw [filter_singleton, ite_eq_left le_rfl]
          · rintro rfl
            exact Or.inr ⟨a, mem_singleton_self a, rfl⟩
        rw [this]
        exact .leaf a
      · set A' := A.erase a with hA'def
        have hA'ne : A'.Nonempty := by
          rw [← ne_empty_iff_nonempty]
          intro h
          rcases (erase_eq_empty_iff A a).1 h with h | h
          · exact hA.ne_empty h
          · exact h1 h
        have hcard : #A' < k := by
          rw [← hk]
          exact card_erase_lt_of_mem ha
        have h' := ih _ hcard A' rfl hA'ne (hr.mono fun b hb => mem_of_mem_erase hb)
        have hnode := IsBinaryClusterTree.node (mem_univ A') (mem_univ {a})
          (disjoint_singleton_right.2 (notMem_erase a A)) h' (.leaf a)
        have hAeq : A' ∪ {a} = A := by
          rw [union_comm, ← insert_eq, insert_erase ha]
        rw [hAeq] at hnode
        -- the clusters below `a` are those of the caterpillar on the other leaves
        have hfilter : ∀ b ∈ A', A.filter (fun c => r c ≤ r b) = A'.filter (fun c => r c ≤ r b) := by
          intro b hb
          ext c
          simp only [mem_filter, hA'def, mem_erase]
          constructor
          · rintro ⟨hc, hcb⟩
            refine ⟨⟨fun hca => ?_, hc⟩, hcb⟩
            subst hca
            have hba := hmax b (mem_of_mem_erase hb)
            exact (ne_of_mem_erase hb) (hr (mem_of_mem_erase hb) hc (le_antisymm hba hcb))
          · rintro ⟨⟨-, hc⟩, hcb⟩
            exact ⟨hc, hcb⟩
        have htop : A.filter (fun c => r c ≤ r a) = A := filter_true_of_mem fun c hc => hmax c hc
        have hcl : catClusters A r = insert A (catClusters A' r ∪ {{a}}) := by
          ext D
          rw [mem_catClusters, mem_insert, mem_union, mem_catClusters, mem_singleton]
          constructor
          · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
            · by_cases hba : b = a
              · subst hba
                exact Or.inl htop
              · have hb' : b ∈ A' := mem_erase.2 ⟨hba, hb⟩
                exact Or.inr (Or.inl (Or.inl ⟨b, hb', (hfilter b hb').symm⟩))
            · by_cases hba : b = a
              · subst hba
                exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl (Or.inr ⟨b, mem_erase.2 ⟨hba, hb⟩, rfl⟩))
          · rintro (rfl | (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | rfl)
            · exact Or.inl ⟨a, ha, htop⟩
            · exact Or.inl ⟨b, mem_of_mem_erase hb, hfilter b hb⟩
            · exact Or.inr ⟨b, mem_of_mem_erase hb, rfl⟩
            · exact Or.inr ⟨a, ha, rfl⟩
        rw [hcl]
        exact hnode
  exact key _ A rfl hA hr

end Caterpillar

section Quartets

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The tree of a family of clusters displays a quartet tree exactly when one of the clusters meets
the four taxa in a cherry. -/
theorem displays_unroot_iff {H : Finset (Finset X)} {s : QuartetTree X} :
    Displays (unroot H) s ↔ ∃ D ∈ H, D ∩ s.taxa ∈ s.val := by
  constructor
  · rintro ⟨A, hA, hs⟩
    rcases mem_unroot.1 hA with ⟨hA', -⟩ | ⟨hA', -⟩
    · exact ⟨A, hA', hs⟩
    · refine ⟨Aᶜ, hA', ?_⟩
      have h := s.sdiff_mem hs
      have e : s.taxa \ (A ∩ s.taxa) = Aᶜ ∩ s.taxa := by
        ext z
        simp only [mem_sdiff, mem_inter, mem_compl]
        tauto
      rwa [e] at h
  · rintro ⟨D, hD, hs⟩
    refine ⟨D, mem_unroot.2 (Or.inl ⟨hD, ?_⟩), hs⟩
    rintro rfl
    have h := s.card_of_mem hs
    rw [univ_inter, s.card_taxa] at h
    omega

omit [Fintype X] in
/-- A set meets four distinct taxa `a, b, c, d` in `{a, b}` exactly when it holds `a`, `b` and
neither `c` nor `d`. -/
theorem inter_four_eq_pair_iff {a b c d : X} (h : ({a, b, c, d} : Finset X).card = 4)
    {D : Finset X} : D ∩ {a, b, c, d} = {a, b} ↔ a ∈ D ∧ b ∈ D ∧ c ∉ D ∧ d ∉ D := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h
  constructor
  · intro hD
    have hm := fun z => Finset.ext_iff.1 hD z
    simp only [mem_inter, mem_insert, mem_singleton] at hm
    refine ⟨((hm a).2 (Or.inl rfl)).1, ((hm b).2 (Or.inr rfl)).1, fun hc => ?_, fun hd => ?_⟩
    · rcases (hm c).1 ⟨hc, by simp⟩ with h' | h'
      · exact hac h'.symm
      · exact hbc h'.symm
    · rcases (hm d).1 ⟨hd, by simp⟩ with h' | h'
      · exact had h'.symm
      · exact hbd h'.symm
  · rintro ⟨ha, hb, hc, hd⟩
    ext z
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hz hc
      · exact absurd hz hd
    · rintro (rfl | rfl)
      · exact ⟨ha, Or.inl rfl⟩
      · exact ⟨hb, Or.inr (Or.inl rfl)⟩

omit [Fintype X] in
/-- A cluster displays the quartet tree `ab|cd` exactly when it holds one cherry and not the
other. -/
theorem inter_mem_quartetTree_iff {a b c d : X} (h : ({a, b, c, d} : Finset X).card = 4)
    {D : Finset X} :
    D ∩ (quartetTree a b c d h).taxa ∈ (quartetTree a b c d h).val ↔
      (a ∈ D ∧ b ∈ D ∧ c ∉ D ∧ d ∉ D) ∨ (c ∈ D ∧ d ∈ D ∧ a ∉ D ∧ b ∉ D) := by
  have h' : ({c, d, a, b} : Finset X).card = 4 := by
    have e : ({c, d, a, b} : Finset X) = {a, b, c, d} := by
      ext z
      simp only [mem_insert, mem_singleton]
      tauto
    rw [e, h]
  have e : ({a, b, c, d} : Finset X) = {c, d, a, b} := by
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  rw [quartetTree_taxa, quartetTree_val, mem_insert, mem_singleton, inter_four_eq_pair_iff h, e,
    inter_four_eq_pair_iff h']

end Quartets

/-! ### The leaves and the augmented caterpillars -/

/-- The leaves of the instance built from a Cyclic Ordering instance on `n` elements, with `N`
leaves in each of the two outer trees: the elements, the leaves of `W`, the leaves of `Z`. -/
abbrev Leaf (n N : ℕ) := Fin n ⊕ Fin N ⊕ Fin N

variable {n N : ℕ}

/-- The leaf of the element `x`. -/
abbrev sp (x : Fin n) : Leaf n N := Sum.inl x

/-- The leaf `i` of `W`. -/
abbrev wl (i : Fin N) : Leaf n N := Sum.inr (Sum.inl i)

/-- The leaf `j` of `Z`. -/
abbrev zl (j : Fin N) : Leaf n N := Sum.inr (Sum.inr j)

/-- The leaves of `W`. -/
def wSet : Finset (Leaf n N) := univ.image wl

/-- The leaves of `Z`. -/
def zSet : Finset (Leaf n N) := univ.image zl

@[simp] theorem sp_notMem_wSet (x : Fin n) : (sp x : Leaf n N) ∉ wSet := by simp [wSet]
@[simp] theorem sp_notMem_zSet (x : Fin n) : (sp x : Leaf n N) ∉ zSet := by simp [zSet]
@[simp] theorem wl_mem_wSet (i : Fin N) : (wl i : Leaf n N) ∈ wSet := by simp [wSet]
@[simp] theorem wl_notMem_zSet (i : Fin N) : (wl i : Leaf n N) ∉ zSet := by simp [zSet]
@[simp] theorem zl_mem_zSet (j : Fin N) : (zl j : Leaf n N) ∈ zSet := by simp [zSet]
@[simp] theorem zl_notMem_wSet (j : Fin N) : (zl j : Leaf n N) ∉ wSet := by simp [wSet]

/-- The ranks of the leaves in the augmented caterpillar with positions `pos`: `i` for the leaf `i`
of `W` and of `Z`, and `N + pos x` for the element `x`, after the leaves of `W`. -/
def rank (pos : Fin n → ℕ) : Leaf n N → ℕ
  | Sum.inl x => N + pos x
  | Sum.inr (Sum.inl i) => i
  | Sum.inr (Sum.inr j) => j

@[simp] theorem rank_sp (pos : Fin n → ℕ) (x : Fin n) : rank pos (sp x : Leaf n N) = N + pos x := rfl
@[simp] theorem rank_wl (pos : Fin n → ℕ) (i : Fin N) : rank pos (wl i : Leaf n N) = i := rfl
@[simp] theorem rank_zl (pos : Fin n → ℕ) (j : Fin N) : rank pos (zl j : Leaf n N) = j := rfl

/-- The rooted augmented caterpillar with positions `pos`: the root joins the rooted caterpillar on
the leaves of `W` and the elements, in the order of their ranks, with that on the leaves of `Z`. -/
def hier (pos : Fin n → ℕ) : Finset (Finset (Leaf n N)) :=
  insert univ (catClusters zSetᶜ (rank pos) ∪ catClusters zSet (rank pos))

/-- The augmented caterpillar `(W|x₁|…|xₙ|Z)` with the elements at the positions `pos`. -/
def tree (pos : Fin n → ℕ) : Finset (Finset (Leaf n N)) := unroot (hier pos)

theorem injOn_rank_left {pos : Fin n → ℕ} (hpos : Function.Injective pos) :
    Set.InjOn (rank (N := N) pos) ↑(zSetᶜ : Finset (Leaf n N)) := by
  rintro (x | i | j) hx (y | i' | j') hy h
  · simp only [rank_sp, Nat.add_left_cancel_iff] at h
    rw [hpos h]
  · simp only [rank_sp, rank_wl] at h
    omega
  · simp at hy
  · simp only [rank_wl, rank_sp] at h
    omega
  · simp only [rank_wl] at h
    rw [Fin.ext h]
  · simp at hy
  · simp at hx
  · simp at hx
  · simp at hx

theorem injOn_rank_zSet (pos : Fin n → ℕ) :
    Set.InjOn (rank (N := N) pos) ↑(zSet : Finset (Leaf n N)) := by
  intro a ha b hb h
  simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range, zSet] at ha hb
  obtain ⟨j, rfl⟩ := ha
  obtain ⟨j', rfl⟩ := hb
  simp only [rank_zl] at h
  rw [Fin.ext h]

/-- The augmented caterpillar is a binary rooted tree on all the leaves. -/
theorem isBinaryClusterTree_hier (hN : 0 < N) {pos : Fin n → ℕ} (hpos : Function.Injective pos) :
    IsBinaryClusterTree univ univ (hier pos : Finset (Finset (Leaf n N))) := by
  have hZ : (zSet : Finset (Leaf n N)).Nonempty := ⟨zl ⟨0, hN⟩, zl_mem_zSet _⟩
  have hL : (zSetᶜ : Finset (Leaf n N)).Nonempty := ⟨wl ⟨0, hN⟩, by simp⟩
  have h := IsBinaryClusterTree.node (mem_univ _) (mem_univ _) disjoint_compl_left
    (isBinaryClusterTree_catClusters hL (injOn_rank_left hpos))
    (isBinaryClusterTree_catClusters hZ (injOn_rank_zSet pos))
  have e : (zSetᶜ ∪ zSet : Finset (Leaf n N)) = univ := by rw [union_comm, union_compl]
  rw [e] at h
  exact h

/-- The augmented caterpillar is a binary tree. -/
theorem isBinaryTree_tree (hN : 0 < N) {pos : Fin n → ℕ} (hpos : Function.Injective pos) :
    IsBinaryTree (tree pos : Finset (Finset (Leaf n N))) :=
  (isBinaryClusterTree_hier hN hpos).isBinaryTree_unroot

/-- A cluster of the rooted augmented caterpillar is all the leaves, a cluster of the caterpillar
on the leaves of `W` and the elements, or one on the leaves of `Z`. -/
theorem mem_hier {pos : Fin n → ℕ} {D : Finset (Leaf n N)} :
    D ∈ hier pos ↔ D = univ ∨ D ∈ catClusters zSetᶜ (rank pos) ∨ D ∈ catClusters zSet (rank pos) := by
  simp only [hier, mem_insert, mem_union]

/-! ### The quartet trees of an augmented caterpillar -/

theorem exists_eq_pair_of_mem' {X : Type*} [DecidableEq X] {P : Finset X} {a : X} (hP : #P = 2)
    (ha : a ∈ P) : ∃ b, b ≠ a ∧ P = {a, b} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hP
  rcases mem_insert.1 ha with rfl | h
  · exact ⟨v, huv.symm, rfl⟩
  · rw [mem_singleton.1 h]
    exact ⟨u, huv, pair_comm u v⟩

theorem card_wzq (i j : Fin N) {x y : Fin n} (hxy : x ≠ y) :
    ({wl i, sp x, sp y, zl j} : Finset (Leaf n N)).card = 4 :=
  TreeMetric.card_four_of_ne (by simp) (by simp) (by simp) (by simpa using hxy) (by simp) (by simp)

/-- The quartet tree `wx|yz` for the leaf `i` of `W`, the leaf `j` of `Z` and two elements. -/
def wzq (i j : Fin N) (x y : Fin n) (hxy : x ≠ y) : QuartetTree (Leaf n N) :=
  quartetTree (wl i) (sp x) (sp y) (zl j) (card_wzq i j hxy)

theorem mem_left_filter {pos : Fin n → ℕ} {b : Leaf n N} {k : ℕ} :
    b ∈ (zSetᶜ : Finset (Leaf n N)).filter (fun c => rank pos c ≤ k) ↔ b ∉ zSet ∧ rank pos b ≤ k := by
  rw [mem_filter, mem_compl]

/-- In an augmented caterpillar, a leaf of `W`, a leaf of `Z` and two elements `x`, `y` form the
quartet tree `wx|yz` exactly when `x` comes before `y`. -/
theorem displays_wzq_iff {pos : Fin n → ℕ} (i j : Fin N) {x y : Fin n} (hxy : x ≠ y) :
    Displays (tree pos) (wzq i j x y hxy) ↔ pos x < pos y := by
  rw [tree, displays_unroot_iff, wzq]
  simp_rw [inter_mem_quartetTree_iff (card_wzq i j hxy)]
  constructor
  · rintro ⟨D, hD, ⟨hw, hx, hy, hz⟩ | ⟨hy, hz, hw, hx⟩⟩
    · rcases mem_hier.1 hD with rfl | hD | hD
      · exact absurd (mem_univ _) hy
      · rcases mem_catClusters.1 hD with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · rw [mem_left_filter] at hx hy
          simp only [sp_notMem_zSet, not_false_eq_true, true_and, rank_sp, not_le] at hx hy
          omega
        · simp only [mem_singleton] at hw hx
          rw [← hx] at hw
          simp at hw
      · exact absurd (subset_of_mem_catClusters hD hx) (sp_notMem_zSet x)
    · rcases mem_hier.1 hD with rfl | hD | hD
      · exact absurd (mem_univ _) hw
      · exact absurd (subset_of_mem_catClusters hD hz) (by simp)
      · exact absurd (subset_of_mem_catClusters hD hy) (sp_notMem_zSet y)
  · intro hlt
    refine ⟨zSetᶜ.filter fun b => rank pos b ≤ rank pos (sp x),
      mem_hier.2 (Or.inr (Or.inl (mem_catClusters.2 (Or.inl ⟨sp x, by simp, rfl⟩)))),
      Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [mem_left_filter]
      refine ⟨wl_notMem_zSet i, ?_⟩
      rw [rank_wl, rank_sp]
      have := i.isLt
      omega
    · rw [mem_left_filter]
      exact ⟨sp_notMem_zSet x, le_rfl⟩
    · rw [mem_left_filter, rank_sp, rank_sp]
      omega
    · rw [mem_left_filter]
      exact fun h => h.1 (zl_mem_zSet j)

/-- The leaves of `W` are the leaves of rank below `N` on the side of the elements. -/
theorem filter_rank_wl {pos : Fin n → ℕ} (i : Fin N) :
    (zSetᶜ : Finset (Leaf n N)).filter (fun b => rank pos b ≤ rank pos (wl i)) =
      wSet.filter (fun b => rank pos b ≤ i) := by
  ext b
  rw [mem_left_filter, mem_filter, rank_wl]
  rcases b with x | i' | j'
  · rw [rank_sp]
    have := i.isLt
    constructor
    · rintro ⟨-, h⟩
      omega
    · rintro ⟨h, -⟩
      exact absurd h (sp_notMem_wSet x)
  · exact ⟨fun h => ⟨wl_mem_wSet i', h.2⟩, fun h => ⟨wl_notMem_zSet i', h.2⟩⟩
  · exact ⟨fun h => absurd (zl_mem_zSet j') h.1, fun h => absurd h.1 (zl_notMem_wSet j')⟩

/-- A quartet tree with two leaves of `W`, or two leaves of `Z`, is displayed by every augmented
caterpillar or by none: the order of the elements does not matter. -/
theorem displays_tree_of_two_le {pos pos' : Fin n → ℕ} {s : QuartetTree (Leaf n N)}
    (hs : 2 ≤ #(s.taxa ∩ wSet) ∨ 2 ≤ #(s.taxa ∩ zSet)) (h : Displays (tree pos) s) :
    Displays (tree pos') s := by
  rw [tree, displays_unroot_iff] at h ⊢
  obtain ⟨D, hD, hDs⟩ := h
  rcases mem_hier.1 hD with rfl | hD | hD
  · exact ⟨univ, mem_hier.2 (Or.inl rfl), hDs⟩
  · rcases mem_catClusters.1 hD with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rcases a with x | i | j
      · -- a cluster with an element holds all the leaves of `W` and none of `Z`
        have hW : (wSet : Finset (Leaf n N)) ⊆
            zSetᶜ.filter (fun b => rank pos b ≤ rank pos (sp x : Leaf n N)) := by
          intro b hb
          simp only [wSet, mem_image, mem_univ, true_and] at hb
          obtain ⟨i, rfl⟩ := hb
          rw [mem_left_filter, rank_wl, rank_sp]
          have := i.isLt
          exact ⟨wl_notMem_zSet i, by omega⟩
        set D := (zSetᶜ : Finset (Leaf n N)).filter
          (fun b => rank pos b ≤ rank pos (sp x : Leaf n N)) with hDdef
        have hDZ : Disjoint D zSet := disjoint_left.2 fun b hb hbZ =>
          (mem_left_filter.1 hb).1 hbZ
        have h2 := s.card_of_mem hDs
        rcases hs with hs | hs
        · -- `D` meets the four taxa in their leaves of `W`
          have hsub : s.taxa ∩ wSet ⊆ D ∩ s.taxa := fun b hb =>
            mem_inter.2 ⟨hW (mem_inter.1 hb).2, (mem_inter.1 hb).1⟩
          have he := eq_of_subset_of_card_le hsub (by omega)
          have hN : 0 < N := by
            obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < #(s.taxa ∩ wSet))
            simp only [wSet, mem_inter, mem_image, mem_univ, true_and] at hb
            obtain ⟨-, i, -⟩ := hb
            exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
          have hWmem : wSet ∈ hier (N := N) pos' := by
            refine mem_hier.2 (Or.inr (Or.inl (mem_catClusters.2 (Or.inl ⟨wl ⟨N - 1, by omega⟩,
              by simp, ?_⟩))))
            rw [filter_rank_wl]
            exact filter_true_of_mem fun b hb => by
              simp only [wSet, mem_image, mem_univ, true_and] at hb
              obtain ⟨i, rfl⟩ := hb
              simp only [rank_wl]
              have := i.isLt
              omega
          refine ⟨wSet, hWmem, ?_⟩
          rw [inter_comm, he]
          exact hDs
        · -- the other cherry is the leaves of `Z`
          have hc := s.sdiff_mem hDs
          have hsub : s.taxa ∩ zSet ⊆ s.taxa \ (D ∩ s.taxa) := fun b hb =>
            mem_sdiff.2 ⟨(mem_inter.1 hb).1, fun hb' =>
              disjoint_left.1 hDZ (mem_inter.1 hb').1 (mem_inter.1 hb).2⟩
          have he := eq_of_subset_of_card_le hsub (by rw [s.card_of_mem hc]; omega)
          have hN : 0 < N := by
            obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < #(s.taxa ∩ zSet))
            simp only [zSet, mem_inter, mem_image, mem_univ, true_and] at hb
            obtain ⟨-, j, -⟩ := hb
            exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          have hZmem : zSet ∈ hier (N := N) pos' := by
            refine mem_hier.2 (Or.inr (Or.inr (mem_catClusters.2 (Or.inl ⟨zl ⟨N - 1, by omega⟩,
              by simp, ?_⟩))))
            exact filter_true_of_mem fun b hb => by
              simp only [zSet, mem_image, mem_univ, true_and] at hb
              obtain ⟨j, rfl⟩ := hb
              simp only [rank_zl]
              have := j.isLt
              omega
          refine ⟨zSet, hZmem, ?_⟩
          rw [inter_comm, he]
          exact hc
      · refine ⟨_, mem_hier.2 (Or.inr (Or.inl (mem_catClusters.2 (Or.inl ⟨wl i, ha, rfl⟩)))), ?_⟩
        rw [filter_rank_wl] at hDs ⊢
        have e : (wSet : Finset (Leaf n N)).filter (fun b => rank pos' b ≤ i) =
            wSet.filter (fun b => rank pos b ≤ i) := filter_congr fun b hb => by
          simp only [wSet, mem_image, mem_univ, true_and] at hb
          obtain ⟨i', rfl⟩ := hb
          rfl
        rw [e]
        exact hDs
      · exact absurd ha (by simp)
    · exact ⟨{a}, mem_hier.2 (Or.inr (Or.inl (mem_catClusters.2 (Or.inr ⟨a, ha, rfl⟩)))), hDs⟩
  · refine ⟨D, mem_hier.2 (Or.inr (Or.inr ?_)), hDs⟩
    rw [catClusters_congr (r' := rank pos) fun a ha => ?_]
    · exact hD
    · simp only [zSet, mem_image, mem_univ, true_and] at ha
      obtain ⟨j, rfl⟩ := ha
      rfl

/-- A quartet tree with one leaf of `W` and one leaf of `Z` that an augmented caterpillar displays is
`wx|yz` for two elements `x` before `y`. -/
theorem eq_wzq_of_displays {pos : Fin n → ℕ} {s : QuartetTree (Leaf n N)}
    (hw : #(s.taxa ∩ wSet) = 1) (hz : #(s.taxa ∩ zSet) = 1) (h : Displays (tree pos) s) :
    ∃ i j x y, ∃ hxy : x ≠ y, pos x < pos y ∧ s = wzq i j x y hxy := by
  obtain ⟨w, hwq⟩ := card_eq_one.1 hw
  obtain ⟨z, hzq⟩ := card_eq_one.1 hz
  have hwm : w ∈ s.taxa ∩ wSet := hwq ▸ mem_singleton_self w
  have hzm : z ∈ s.taxa ∩ zSet := hzq ▸ mem_singleton_self z
  rw [tree, displays_unroot_iff] at h
  obtain ⟨D, hD, hDs⟩ := h
  have h2 := s.card_of_mem hDs
  rcases mem_hier.1 hD with rfl | hD | hD
  · rw [univ_inter, s.card_taxa] at h2
    omega
  · rcases mem_catClusters.1 hD with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rcases a with x0 | i0 | j0
      · set D := zSetᶜ.filter (fun b => rank pos b ≤ rank pos (sp x0)) with hDdef
        have hwD : w ∈ D := by
          have := (mem_inter.1 hwm).2
          simp only [wSet, mem_image, mem_univ, true_and] at this
          obtain ⟨i, rfl⟩ := this
          rw [hDdef, mem_left_filter, rank_wl, rank_sp]
          have := i.isLt
          exact ⟨wl_notMem_zSet i, by omega⟩
        have hzD : z ∉ D := fun hzD => (mem_left_filter.1 hzD).1 (mem_inter.1 hzm).2
        obtain ⟨b, hbw, hC⟩ := exists_eq_pair_of_mem' h2 (mem_inter.2 ⟨hwD, (mem_inter.1 hwm).1⟩)
        have hc2 := s.card_of_mem (s.sdiff_mem hDs)
        have hzc : z ∈ s.taxa \ (D ∩ s.taxa) :=
          mem_sdiff.2 ⟨(mem_inter.1 hzm).1, fun h' => hzD (mem_inter.1 h').1⟩
        obtain ⟨c, hcz, hC'⟩ := exists_eq_pair_of_mem' hc2 hzc
        have hbC : b ∈ D ∩ s.taxa := hC ▸ by simp
        have hcC : c ∈ s.taxa \ (D ∩ s.taxa) := hC' ▸ by simp
        -- `b` and `c` are elements
        have hbW : b ∉ wSet := fun hb => hbw (by
          have : b ∈ s.taxa ∩ wSet := mem_inter.2 ⟨(mem_inter.1 hbC).2, hb⟩
          rw [hwq] at this
          exact mem_singleton.1 this)
        have hbZ : b ∉ zSet := fun hb => (mem_left_filter.1 (mem_inter.1 hbC).1).1 hb
        have hcZ : c ∉ zSet := fun hc => hcz (by
          have : c ∈ s.taxa ∩ zSet := mem_inter.2 ⟨(mem_sdiff.1 hcC).1, hc⟩
          rw [hzq] at this
          exact mem_singleton.1 this)
        have hcW : c ∉ wSet := fun hc => by
          have : c ∈ s.taxa ∩ wSet := mem_inter.2 ⟨(mem_sdiff.1 hcC).1, hc⟩
          rw [hwq, mem_singleton] at this
          subst this
          exact (mem_sdiff.1 hcC).2 (mem_inter.2 ⟨hwD, (mem_inter.1 hwm).1⟩)
        rcases b with x | i | j
        · rcases c with y | i | j
          · have hxD := (mem_inter.1 hbC).1
            have hyD : sp y ∉ D := fun h' =>
              (mem_sdiff.1 hcC).2 (mem_inter.2 ⟨h', (mem_sdiff.1 hcC).1⟩)
            rw [hDdef, mem_left_filter, rank_sp, rank_sp] at hxD hyD
            simp only [sp_notMem_zSet, not_false_eq_true, true_and, not_le] at hxD hyD
            have hxy : x ≠ y := by
              rintro rfl
              omega
            have := (mem_inter.1 hwm).2
            simp only [wSet, mem_image, mem_univ, true_and] at this
            obtain ⟨i, rfl⟩ := this
            have := (mem_inter.1 hzm).2
            simp only [zSet, mem_image, mem_univ, true_and] at this
            obtain ⟨j, rfl⟩ := this
            refine ⟨i, j, x, y, hxy, by omega, ?_⟩
            refine TreeMetric.eq_of_mem_of_taxa_eq (B := {wl i, sp x}) (by rw [← hC]; exact hDs)
              (by simp [wzq]) ?_
            rw [wzq, quartetTree_taxa]
            have ht : s.taxa = (D ∩ s.taxa) ∪ (s.taxa \ (D ∩ s.taxa)) := by
              rw [union_sdiff_of_subset inter_subset_right]
            rw [ht, hC', hC]
            ext t
            simp only [mem_union, mem_insert, mem_singleton]
            tauto
          · exact absurd (by simp [wSet]) hcW
          · exact absurd (by simp [zSet]) hcZ
        · exact absurd (by simp [wSet]) hbW
        · exact absurd (by simp [zSet]) hbZ
      · -- a cluster below the leaf `i0` of `W` holds only leaves of `W`
        have hsub : (zSetᶜ.filter fun b => rank pos b ≤ rank pos (wl i0)) ∩ s.taxa ⊆
            s.taxa ∩ wSet := by
          rw [filter_rank_wl]
          intro b hb
          exact mem_inter.2 ⟨(mem_inter.1 hb).2, (mem_filter.1 (mem_inter.1 hb).1).1⟩
        have h2' : #((zSetᶜ.filter fun b => rank pos b ≤ rank pos (wl i0)) ∩ s.taxa) = 2 := h2
        have := card_le_card hsub
        omega
      · exact absurd ha (by simp)
    · have := card_le_card (inter_subset_left : {a} ∩ s.taxa ⊆ {a})
      rw [card_singleton] at this
      omega
  · have hsub : D ∩ s.taxa ⊆ s.taxa ∩ zSet := fun b hb =>
      mem_inter.2 ⟨(mem_inter.1 hb).2, subset_of_mem_catClusters hD (mem_inter.1 hb).1⟩
    have := card_le_card hsub
    omega

end External.LafondScornavacca2019
