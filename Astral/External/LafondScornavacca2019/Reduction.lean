module

public import Astral.External.LafondScornavacca2019.Counting
public import Mathlib.Order.Extension.Linear
public import Mathlib.Algebra.BigOperators.Fin
public import Phylogenetics.Tree.Detach

/-!
# The correctness of Lafond and Scornavacca's reduction

M. Lafond, C. Scornavacca, *On the Weighted Quartet Consensus problem*, Theor. Comput. Sci. 769
(2019) 1–17, Theorem 1, proof: an instance of Cyclic Ordering is satisfiable exactly when some binary
tree shares at least `K_wz + K_out + 4m|W||Z|` quartet trees, with multiplicity, with the gene trees
of the reduction.

## The argument

The source first proves that every optimal tree is a `(W, Z)`-augmented caterpillar (its Lemma 3),
and reads an ordering of the elements off it. Here the bound needs no optimal tree. For any tree `M`
and any leaves `w` of `W` and `z` of `Z`, the relation "`M` displays `wx|yz`" is a strict partial
order on the elements (`rel_asymm`, `rel_trans`): two sides of `M` that hold `w` and avoid `z` are
nested. If no ordering satisfies the triples, then for every `w`, `z` some triple has at most one of
its pairs in this order, since otherwise a linear extension of it would satisfy all the triples
(`exists_equiv_lt_of_strictOrder`, Lemma 1). The count of the source then goes through for `M`
itself.
-/

@[expose] public noncomputable section

namespace External.LafondScornavacca2019

open Finset Phylogenetics
open scoped Classical

variable {n N : ℕ}

/-! ### The relation `wx|yz` of a tree -/

theorem rel_irrefl (M : Finset (Finset (Leaf n N))) (i j : Fin N) (x : Fin n) : ¬ Rel M i j x x :=
  fun ⟨h, _⟩ => h rfl

/-- A tree does not display both `wx|yz` and `wy|xz`. -/
theorem rel_asymm {M : Finset (Finset (Leaf n N))} (hM : IsUnrootedTree M) (i j : Fin N)
    {x y : Fin n} (h : Rel M i j x y) : ¬ Rel M i j y x := by
  rintro ⟨h', hd'⟩
  obtain ⟨hxy, hd⟩ := h
  have ht : (wzq i j x y hxy).taxa = (wzq i j y x h').taxa := by
    rw [wzq_taxa, wzq_taxa]
    ext b
    simp only [mem_insert, mem_singleton]
    tauto
  exact hxy (wzq_inj (hM.displays_unique hd hd' ht)).2.2.1

/-- If a tree displays `wx|yz` and `wy|uz`, it displays `wx|uz`: the sides that show the first two
quartet trees both hold `w` and avoid `z`, so they are nested. -/
theorem rel_trans {M : Finset (Finset (Leaf n N))} (hM : IsUnrootedTree M) (i j : Fin N)
    {x y u : Fin n} (h1 : Rel M i j x y) (h2 : Rel M i j y u) : Rel M i j x u := by
  have hxu : x ≠ u := by
    rintro rfl
    exact rel_asymm hM i j h1 h2
  have h2le : 2 ≤ Fintype.card (Leaf n N) := by
    have := Fintype.card_le_of_injective (fun b : Bool => if b then (wl i : Leaf n N) else zl j)
      (fun a b h => by cases a <;> cases b <;> simp_all)
    simpa using this
  have hS := hM.isSplitFamily h2le
  obtain ⟨hxy, hd1⟩ := h1
  obtain ⟨hyu, hd2⟩ := h2
  rw [wzq, TreeMetric.displays_quartetTree_iff hS] at hd1 hd2
  obtain ⟨A, hA, hwA, hxA, hyA, hzA⟩ := hd1
  obtain ⟨B, hB, hwB, hyB, huB, hzB⟩ := hd2
  have hAB : A ⊆ B := by
    rcases hM.compatible hA hB with h | h | h | h
    · exact h
    · exact absurd (h hyB) hyA
    · exact absurd hwB (disjoint_left.1 h hwA)
    · exact absurd (h ▸ mem_univ (zl j : Leaf n N)) (by simp [hzA, hzB])
  refine ⟨hxu, ?_⟩
  rw [wzq, TreeMetric.displays_quartetTree_iff hS]
  exact ⟨A, hA, hwA, hxA, fun h => huB (hAB h), hzA⟩

/-- A strict order on the elements extends to a linear ordering (Szpilrajn). -/
theorem exists_equiv_lt_of_strictOrder (R : Fin n → Fin n → Prop) (hirr : ∀ x, ¬ R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) : ∃ π : Fin n ≃ Fin n, ∀ x y, R x y → π x < π y := by
  let r : Fin n → Fin n → Prop := fun x y => x = y ∨ R x y
  have : IsPartialOrder (Fin n) r :=
    { refl := fun x => Or.inl rfl
      trans := fun x y z hxy hyz => by
        rcases hxy with rfl | hxy
        · exact hyz
        · rcases hyz with rfl | hyz
          · exact Or.inr hxy
          · exact Or.inr (htrans _ _ _ hxy hyz)
      antisymm := fun x y hxy hyx => by
        rcases hxy with rfl | hxy
        · rfl
        · rcases hyx with rfl | hyx
          · rfl
          · exact absurd (htrans _ _ _ hxy hyx) (hirr x) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  -- the rank of `x`: the number of elements below it
  let f : Fin n → ℕ := fun x => #(univ.filter fun y => s y x ∧ y ≠ x)
  have hlt : ∀ x y, s x y → x ≠ y → f x < f y := by
    intro x y hxy hne
    have hsub : insert x (univ.filter fun z => s z x ∧ z ≠ x) ⊆
        univ.filter fun z => s z y ∧ z ≠ y := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_filter.2 ⟨mem_univ _, hxy, hne⟩
      · obtain ⟨-, hzx, hzne⟩ := mem_filter.1 hz
        refine mem_filter.2 ⟨mem_univ _, hs.trans _ _ _ hzx hxy, fun e => ?_⟩
        subst e
        exact hne (hs.antisymm _ _ hxy hzx)
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp)] at this
    exact this
  have hf : ∀ x, f x < n := fun x => by
    have : univ.filter (fun y => s y x ∧ y ≠ x) ⊆ univ.erase x := fun y hy =>
      mem_erase.2 ⟨(mem_filter.1 hy).2.2, mem_univ _⟩
    have h := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
    have := x.isLt
    exact Nat.lt_of_le_of_lt h (Nat.sub_lt (by omega) one_pos)
  let g : Fin n → Fin n := fun x => ⟨f x, hf x⟩
  have hg : Function.Injective g := by
    intro x y h
    by_contra hne
    have h' : f x = f y := congrArg Fin.val h
    rcases hs.total x y with hxy | hyx
    · exact absurd h' (hlt x y hxy hne).ne
    · exact absurd h'.symm (hlt y x hyx (Ne.symm hne)).ne
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), fun x y hR => ?_⟩
  have hne : x ≠ y := fun e => hirr x (e ▸ hR)
  show f x < f y
  exact hlt x y (hrs x y (Or.inr hR)) hne

/-! ### The count over the gene trees, for each leaf of `W` and of `Z` -/

/-- The number of pairs of a triple `t` in the order `R`: among `(a, b)`, `(b, c)`, `(c, a)`. -/
def pairCount (R : Fin n → Fin n → Prop) (t : Fin n × Fin n × Fin n) : ℕ :=
  ∑ r : Fin 3, if R (pairOf t r).1 (pairOf t r).2 then 1 else 0

theorem pairCount_eq (R : Fin n → Fin n → Prop) (t : Fin n × Fin n × Fin n) :
    pairCount R t = (if R t.1 t.2.1 then 1 else 0) + (if R t.2.1 t.2.2 then 1 else 0) +
      (if R t.2.2 t.1 then 1 else 0) := by
  rw [pairCount, Fin.sum_univ_three]
  rfl

/-- The pairs `x` before `y` in the gene trees of the triple `C k` for which `R x y`: over the three
pairs, each pair of its two caterpillars. -/
theorem sum_gene_eq {m : ℕ} {C : Fin m → Fin n × Fin n × Fin n} (hC : Distinct C)
    (R : Fin n → Fin n → Prop) (hirr : ∀ x, ¬ R x x) (k : Fin m) :
    ∑ r : Fin 3, ∑ d : Bool, #(univ.filter fun p : Fin n × Fin n =>
        genePos C (k, r, d) p.1 < genePos C (k, r, d) p.2 ∧ R p.1 p.2) =
      ∑ r : Fin 3, #(univ.filter fun p : Fin n × Fin n =>
        R p.1 p.2 ∧ p ≠ pairOf (C k) r ∧ p ≠ ((pairOf (C k) r).2, (pairOf (C k) r).1)) +
      2 * pairCount R (C k) := by
  rw [pairCount, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]
  simp only [genePos, ite_true, Bool.false_eq_true, ite_false]
  exact fwd_add_bwd R (pairOf_ne (hC k) r) hirr

/-- The score's part from the quartet trees with one leaf of `W` and one of `Z`. -/
theorem sum_WZ_eq {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) (M : Finset (Finset (Leaf n N))) :
    ∑ g, #(univ.filter fun s => (Displays M s ∧ Displays (geneTree (N := N) C g) s) ∧ IsWZ s) =
      ∑ i, ∑ j, ∑ k, ∑ r : Fin 3, ∑ d : Bool, #(univ.filter fun p : Fin n × Fin n =>
        genePos C (k, r, d) p.1 < genePos C (k, r, d) p.2 ∧ Rel M i j p.1 p.2) := by
  refine (sum_congr rfl fun g _ => card_WZ_eq M (genePos C g)).trans ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]

/-! ### The reduction -/

/-- The threshold of the instance: `K_wz + K_out + 4m|W||Z|` in the source, with `K_wz = 6m·bCount n N`
quartet trees with two leaves of `W` or of `Z` (defined before its Remark 1), and
`K_out = 3m|W||Z|(C(n - 2, 2) + 2(n - 2))`, half the out-quartets (defined before its Lemma 2), which is
`3m|W||Z|(C(n, 2) - 1)`. -/
def threshold (n m N : ℕ) : ℕ := 6 * m * bCount n N + N ^ 2 * (m * (3 * (n.choose 2 - 1)) + 4 * m)

theorem card_index (m : ℕ) : Fintype.card (Fin m × Fin 3 × Bool) = 6 * m := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- **The reduction from Cyclic Ordering** (`lafond2019:thm:np-hard`, Lafond, Scornavacca 2019,
Theorem 1, proof). For an instance of Cyclic Ordering with the triples `C` of distinct elements, and
outer trees with `N > 6mn⁴` leaves, the instance is satisfiable exactly when some binary tree shares
at least `threshold n m N` quartet trees, with multiplicity, with the `6m` gene trees.

Departure from the source: its construction and its counts, with rooted caterpillars for `W` and
`Z` and `N > 6mn⁴` for `|W| = |Z| = (nm)¹⁰⁰`. For the converse, the source takes an optimal tree,
which its Lemma 3 shows to be a `(W, Z)`-augmented caterpillar, and orders the elements along it.
Here, for any binary tree `M` and any leaves `w`, `z`, the relation `wx|yz` of `M` is a strict
partial order whose linear extensions, one for each pair `w`, `z`, play the role of that ordering, and the quartet trees with two
leaves of `W` or of `Z` are bounded by those of a gene tree: Lemma 3 is not needed. -/
theorem reduction {m : ℕ} (C : Fin m → Fin n × Fin n × Fin n) (hC : Distinct C)
    (hN : 6 * m * n ^ 4 < N) :
    CyclicOrdering.Satisfiable (List.ofFn C) ↔
      ∃ M : Finset (Finset (Leaf n N)), IsBinaryTree M ∧ threshold n m N ≤ score' C M := by
  have hN0 : 0 < N := by omega
  have hmem : ∀ k, C k ∈ List.ofFn C := fun k => List.mem_ofFn.2 ⟨k, rfl⟩
  constructor
  · -- an ordering that satisfies the triples gives the augmented caterpillar
    rintro ⟨π, hπ⟩
    let pos : Fin n → ℕ := fun x => π x
    have hpos : Function.Injective pos := fun x y h => π.injective (Fin.ext h)
    refine ⟨tree pos, isBinaryTree_tree hN0 hpos, ?_⟩
    have hdec : ∀ g, #(univ.filter fun s => Displays (tree pos) s ∧
        Displays (geneTree (N := N) C g) s) ≥
        #(univ.filter fun s => (Displays (tree pos) s ∧ Displays (geneTree (N := N) C g) s) ∧ IsB s) +
        #(univ.filter fun s => (Displays (tree pos) s ∧ Displays (geneTree (N := N) C g) s) ∧ IsWZ s) :=
      fun g => by
        rw [card_filter_eq_add (fun s => Displays (tree pos) s ∧ Displays (geneTree (N := N) C g) s)]
        omega
    have hB : ∑ g, #(univ.filter fun s => (Displays (tree pos) s ∧
        Displays (geneTree (N := N) C g) s) ∧ IsB s) = 6 * m * bCount n N := by
      simp_rw [card_B_tree (N := N) C pos]
      rw [sum_const, card_univ, card_index, smul_eq_mul]
    -- for each leaf of `W` and of `Z`, the pairs in order: every triple has two of its pairs
    have hRel : ∀ (i j : Fin N) x y, Rel (tree pos) i j x y ↔ π x < π y := fun i j x y => by
      rw [rel_tree_iff pos]
      rfl
    have hWZ : ∑ g, #(univ.filter fun s => (Displays (tree pos) s ∧
        Displays (geneTree (N := N) C g) s) ∧ IsWZ s) =
        N ^ 2 * (m * (3 * (n.choose 2 - 1)) + 4 * m) := by
      rw [sum_WZ_eq (N := N) C]
      have hk : ∀ (i j : Fin N) k, ∑ r : Fin 3, ∑ d : Bool, #(univ.filter fun p : Fin n × Fin n =>
          genePos C (k, r, d) p.1 < genePos C (k, r, d) p.2 ∧ Rel (tree pos) i j p.1 p.2) =
          3 * (n.choose 2 - 1) + 4 := by
        intro i j k
        rw [sum_gene_eq hC _ (rel_irrefl _ i j) k]
        have hpairs : ∀ r : Fin 3, #(univ.filter fun p : Fin n × Fin n =>
            Rel (tree pos) i j p.1 p.2 ∧ p ≠ pairOf (C k) r ∧
              p ≠ ((pairOf (C k) r).2, (pairOf (C k) r).1)) = n.choose 2 - 1 := fun r => by
          rw [← card_lt_eq hpos (pairOf_ne (hC k) r)]
          congr 1
          refine filter_congr fun p _ => ?_
          rw [rel_tree_iff pos]
        simp_rw [hpairs]
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        have h2 : pairCount (Rel (tree pos) i j) (C k) = 2 := by
          obtain ⟨hab, hbc, hca⟩ := hC k
          have hc := (isCyclic_iff hab hbc hca).1 (hπ _ (hmem k))
          rw [pairCount_eq]
          simp only [hRel]
          exact hc
        rw [h2]
      simp_rw [hk]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    unfold score' threshold
    calc 6 * m * bCount n N + N ^ 2 * (m * (3 * (n.choose 2 - 1)) + 4 * m)
        = ∑ g, (#(univ.filter fun s => (Displays (tree pos) s ∧
            Displays (geneTree (N := N) C g) s) ∧ IsB s) +
          #(univ.filter fun s => (Displays (tree pos) s ∧
            Displays (geneTree (N := N) C g) s) ∧ IsWZ s)) := by
          rw [sum_add_distrib, hB, hWZ]
      _ ≤ _ := sum_le_sum fun g _ => hdec g
  · -- otherwise, every tree falls short
    rintro ⟨M, hM, hge⟩
    by_contra hsat
    have hU := hM.isUnrootedTree
    -- for each leaf of `W` and of `Z`, some triple has at most one pair in order
    have hbad : ∀ i j, ∃ k, pairCount (Rel M i j) (C k) ≤ 1 := by
      intro i j
      by_contra hall
      push Not at hall
      obtain ⟨π, hπ⟩ := exists_equiv_lt_of_strictOrder (Rel M i j) (rel_irrefl M i j)
        (fun x y z hxy hyz => rel_trans hU i j hxy hyz)
      refine hsat ⟨π, fun t ht => ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ht
      obtain ⟨hab, hbc, hca⟩ := hC k
      rw [isCyclic_iff hab hbc hca]
      have hk := hall k
      rw [pairCount_eq] at hk
      have hmono : ∀ x y, (if Rel M i j x y then 1 else 0) ≤ (if π x < π y then 1 else 0) :=
        fun x y => by
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (hπ x y h1) h2
          · exact Nat.zero_le _
          · exact le_rfl
      have h1 := hmono (C k).1 (C k).2.1
      have h2 := hmono (C k).2.1 (C k).2.2
      have h3 := hmono (C k).2.2 (C k).1
      have hπab : π (C k).1 ≠ π (C k).2.1 := fun e => hab (π.injective e)
      have hπbc : π (C k).2.1 ≠ π (C k).2.2 := fun e => hbc (π.injective e)
      have hπca : π (C k).2.2 ≠ π (C k).1 := fun e => hca (π.injective e)
      simp only [Fin.lt_def] at h1 h2 h3 ⊢
      have := Fin.val_ne_of_ne hπab
      have := Fin.val_ne_of_ne hπbc
      have := Fin.val_ne_of_ne hπca
      split_ifs at h1 h2 h3 hk ⊢ <;> omega
    -- the count for each leaf of `W` and of `Z`
    have hk : ∀ i j, ∑ k, ∑ r : Fin 3, ∑ d : Bool, #(univ.filter fun p : Fin n × Fin n =>
        genePos C (k, r, d) p.1 < genePos C (k, r, d) p.2 ∧ Rel M i j p.1 p.2) + 2 ≤
        m * (3 * (n.choose 2 - 1)) + 4 * m := by
      intro i j
      simp_rw [sum_gene_eq hC _ (rel_irrefl M i j)]
      have hle : ∀ k, ∑ r : Fin 3, #(univ.filter fun p : Fin n × Fin n =>
          Rel M i j p.1 p.2 ∧ p ≠ pairOf (C k) r ∧ p ≠ ((pairOf (C k) r).2, (pairOf (C k) r).1)) ≤
          3 * (n.choose 2 - 1) := fun k => by
        refine (sum_le_sum fun r _ => card_asymm_le (Rel M i j) (fun x y h => rel_asymm hU i j h)
          (pairOf_ne (hC k) r)).trans ?_
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      -- every triple has at most two pairs in order, and one at most one
      have hle2 : ∀ k, pairCount (Rel M i j) (C k) ≤ 2 := fun k => by
        rw [pairCount_eq]
        have hc : ¬ (Rel M i j (C k).1 (C k).2.1 ∧ Rel M i j (C k).2.1 (C k).2.2 ∧
            Rel M i j (C k).2.2 (C k).1) := fun ⟨h1, h2, h3⟩ =>
          rel_irrefl M i j _ (rel_trans hU i j (rel_trans hU i j h1 h2) h3)
        split_ifs <;> simp_all
      obtain ⟨k0, hk0⟩ := hbad i j
      have hsum : ∑ k, pairCount (Rel M i j) (C k) + 1 ≤ 2 * m := by
        rw [← Finset.add_sum_erase univ _ (mem_univ k0)]
        have : ∑ k ∈ univ.erase k0, pairCount (Rel M i j) (C k) ≤ 2 * (m - 1) := by
          refine (sum_le_sum fun k _ => hle2 k).trans ?_
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul,
            mul_comm]
        have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact k0.elim0
        omega
      rw [sum_add_distrib]
      have h1 := sum_le_sum fun k (_ : k ∈ univ) => hle k
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
      rw [← mul_sum]
      omega
    -- the three parts of the score
    have hparts : ∀ g, #(univ.filter fun s => Displays M s ∧ Displays (geneTree (N := N) C g) s) ≤
        bCount n N +
          #(univ.filter fun s => (Displays M s ∧ Displays (geneTree (N := N) C g) s) ∧ IsWZ s) +
          (n ^ 4 + 2 * N * n ^ 3) := fun g => by
      rw [card_filter_eq_add (fun s => Displays M s ∧ Displays (geneTree (N := N) C g) s)]
      have h1 := card_B_le C M g
      have h3 := card_R_le M (isBinaryTree_geneTree hN0 C g).isUnrootedTree
      unfold geneTree at h1 h3 ⊢
      omega
    have hscore : score' C M ≤ 6 * m * bCount n N +
        ∑ i, ∑ j, ∑ k, ∑ r : Fin 3, ∑ d : Bool, #(univ.filter fun p : Fin n × Fin n =>
          genePos C (k, r, d) p.1 < genePos C (k, r, d) p.2 ∧ Rel M i j p.1 p.2) +
        6 * m * (n ^ 4 + 2 * N * n ^ 3) := by
      unfold score'
      refine (sum_le_sum fun g _ => hparts g).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ, card_index,
        smul_eq_mul, smul_eq_mul, sum_WZ_eq C]
    have htot : ∑ i, ∑ j, ∑ k, ∑ r : Fin 3, ∑ d : Bool, #(univ.filter fun p : Fin n × Fin n =>
        genePos C (k, r, d) p.1 < genePos C (k, r, d) p.2 ∧ Rel M i j p.1 p.2) + 2 * N ^ 2 ≤
        N ^ 2 * (m * (3 * (n.choose 2 - 1)) + 4 * m) := by
      have h := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hk i j
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
      nlinarith [h]
    -- the outer trees outweigh the quartet trees of the third kind
    have hbig : 6 * m * (n ^ 4 + 2 * N * n ^ 3) < 2 * N ^ 2 := by
      have h3 : 12 * m * N * n ^ 3 ≤ 2 * (6 * m * n ^ 4 * N) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
          calc 12 * m * N * n ^ 3 ≤ 12 * m * N * n ^ 4 := Nat.mul_le_mul_left _ this
            _ = 2 * (6 * m * n ^ 4 * N) := by ring
      have h4 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hN)
      have h5 : 6 * m * (n ^ 4 + 2 * N * n ^ 3) = 6 * m * n ^ 4 + 12 * m * N * n ^ 3 := by ring
      rw [h5, sq]
      rw [Nat.succ_mul] at h4
      generalize 6 * m * n ^ 4 = a at *
      generalize 12 * m * N * n ^ 3 = b at *
      generalize a * N = c at *
      generalize N * N = e at *
      omega
    unfold threshold at hge
    omega

end External.LafondScornavacca2019
