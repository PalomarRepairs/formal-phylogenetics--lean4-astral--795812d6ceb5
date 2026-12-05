module

public import Astral.Approach.Theorem1
public import Astral.Approach.Tripartitions
public import Phylogenetics.Hierarchy.Counts

/-!
# The running time of ASTRAL, as counts of operations

Mirarab et al. 2014, Section 2, Theorem 1 ("runs in `O(n²x²k)` time ... If `𝒳` is the set of
bipartitions from the gene trees, then `x = O(nk)`, and so ASTRAL runs in `O(n⁴k³)` time"), and its
supplement, Section 1, Theorem 1 and Corollary 1, whose proof counts three steps:

1. computing the allowed tripartitions `(A'|A - A'|S - A)` from `X*`, "taking `O(nx²)` time, and
   producing a set of `O(x²)` allowed tripartitions";
2. computing the weight of each allowed tripartition by comparing it with each of the `O(nk)`
   tripartitions of the gene trees, "each comparison takes `O(n)` time";
3. the dynamic program, which for each `A ∈ X*` "looks at every `A' ∈ X*` that is a subset of `A`,
   and then performs `O(1)` operations".

## Conventions

There is no machine model: each count is the number of the operations that the supplement charges,
read from what the step enumerates. Step 1 charges `n` for each pair `(A, A')` of an allowed
cluster or `S` and an allowed cluster; step 2 charges `n` for each pair of an allowed tripartition
and a node of a gene tree; step 3 charges `1` for each pair `A' ⊂ A`. The nodes of a gene tree are
its tripartitions (`Astral.vertices`).

An allowed tripartition `(A'|A - A'|S - A)` is the pair `(A, A')`, and also the pair `(A, A - A')`:
the counts charge both, which at most doubles them. Step 3 charges `A = S` too, whose value `C(S)`
the dynamic program computes last; the supplement speaks of "every `A ∈ X*`".

The bounds need at least one gene tree: with none, step 1 still costs `O(nx²)`, which the
supplement's sum `O(x² + n²kx²) = O(n²kx²)` absorbs into the weights. The gene trees are binary, as
in the supplement: step 2 compares each allowed tripartition with the tripartitions of the gene
trees, their nodes of degree three (`Astral.supp_W`).
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics Phylogenetics.TreeMetric
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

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

/-- Half of the sides of a binary tree avoid a given species: a binary tree on `n ≥ 2` species has
`2n - 3` splits. -/
theorem card_filter_notMem {T : Finset (Finset X)} (hT : IsBinaryTree T) (hX : 2 ≤ Fintype.card X)
    (r : X) : #(T.filter fun A => r ∉ A) = 2 * Fintype.card X - 3 := by
  obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
  have htot := counts_card_unroot hH hX
  have hU : IsUnrootedTree (unroot H) := ⟨H, hH.1, rfl⟩
  have hsplit := card_filter_add_card_filter_not (s := unroot H) (fun A => r ∉ A)
  have hsym : #((unroot H).filter fun A => r ∉ A) = #((unroot H).filter fun A => ¬ r ∉ A) := by
    refine card_bij (fun A _ => Aᶜ) (fun A hA => ?_) (fun A _ B _ h => compl_injective h)
      (fun B hB => ⟨Bᶜ, ?_, compl_compl B⟩)
    · obtain ⟨hA, hr⟩ := mem_filter.1 hA
      exact mem_filter.2 ⟨hU.compl_mem hA, by simpa using hr⟩
    · obtain ⟨hB, hr⟩ := mem_filter.1 hB
      exact mem_filter.2 ⟨hU.compl_mem hB, by simpa using hr⟩
  omega

/-- An unrooted binary tree on `n` species has at most `n` nodes. -/
theorem card_vertices_le {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    #(vertices T) ≤ Fintype.card X := by
  have hU := hT.isUnrootedTree
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨r⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    have hS := hU.isSplitFamily hX
    -- the side opposite the block of `r` at a node determines the node
    have hmap : ∀ P ∈ vertices T, (blockOf P r)ᶜ ∈ T.filter fun A => r ∉ A ∧ 2 ≤ #A := by
      intro P hP
      have hV : IsVertexPartition T P := (mem_filter.1 hP).2
      have hb := blockOf_mem hV r
      refine mem_filter.2 ⟨hS.compl_mem _ (hV.mem _ hb), by simpa using mem_blockOf hV r, ?_⟩
      obtain ⟨B₁, hB₁, hB₁r, -⟩ := exists_block_ne hV (blockOf P r) (blockOf P r)
      obtain ⟨B₂, hB₂, hB₂r, hB₂₁⟩ := exists_block_ne hV (blockOf P r) B₁
      obtain ⟨x₁, hx₁⟩ := hU.nonempty_of_mem (hV.mem _ hB₁)
      obtain ⟨x₂, hx₂⟩ := hU.nonempty_of_mem (hV.mem _ hB₂)
      have hne : x₁ ≠ x₂ := fun e =>
        disjoint_left.1 (hV.pairwiseDisjoint _ hB₁ _ hB₂ (Ne.symm hB₂₁)) hx₁ (by rw [e]; exact hx₂)
      have hout : ∀ {B : Finset X} {x : X}, B ∈ P → B ≠ blockOf P r → x ∈ B →
          x ∈ (blockOf P r)ᶜ := fun hB hBr hx => mem_compl.2 fun h =>
        disjoint_left.1 (hV.pairwiseDisjoint _ hB _ hb hBr) hx h
      have : ({x₁, x₂} : Finset X) ⊆ (blockOf P r)ᶜ := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hout hB₁ hB₁r hx₁
        · rw [mem_singleton.1 hz]
          exact hout hB₂ hB₂r hx₂
      have := card_le_card this
      rwa [card_pair hne] at this
    have hinj : Set.InjOn (fun P => (blockOf P r)ᶜ) (vertices T : Set (Finset (Finset X))) := by
      intro P hP P' hP' h
      have hV : IsVertexPartition T P := (mem_filter.1 hP).2
      have hV' : IsVertexPartition T P' := (mem_filter.1 hP').2
      have e := nodeOfSide_compl_block hS hV (blockOf_mem hV r) (mem_blockOf hV r)
      have e' := nodeOfSide_compl_block hS hV' (blockOf_mem hV' r) (mem_blockOf hV' r)
      rw [← e, ← e']
      exact congrArg _ h
    have hle := card_le_card_of_injOn _ hmap hinj
    -- the sides avoiding `r`: `2n - 3`, of which `n - 1` are singletons
    have hsing : ((univ.erase r).image fun x => ({x} : Finset X)) ⊆
        T.filter fun A => r ∉ A ∧ ¬ 2 ≤ #A := by
      intro A hA
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hA
      exact mem_filter.2 ⟨hS.singleton_mem x, by simpa using (ne_of_mem_erase hx).symm, by simp⟩
    have hcs : #((univ.erase r).image fun x => ({x} : Finset X)) = Fintype.card X - 1 := by
      rw [card_image_of_injective _ singleton_injective, card_erase_of_mem (mem_univ r), card_univ]
    have hhalf := card_filter_notMem hT hX r
    have hsum : #(T.filter fun A => r ∉ A ∧ 2 ≤ #A) + #(T.filter fun A => r ∉ A ∧ ¬ 2 ≤ #A) =
        #(T.filter fun A => r ∉ A) := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun A _ h h' => h'.2 h.2), ← filter_or]
      congr 1
      ext A
      simp only [mem_filter]
      tauto
    have := card_le_card hsing
    omega
  · rw [eq_empty_of_card_lt_two (by omega) hU] at *
    have : vertices (∅ : Finset (Finset X)) = ∅ := by
      ext P
      simp only [vertices, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hV
      obtain ⟨B, hB⟩ : P.Nonempty := card_pos.1 (by have := hV.three_le; omega)
      exact notMem_empty _ (hV.mem B hB)
    rw [this, card_empty]
    exact Nat.zero_le _

/-- **Theorem 1 of the supplement** (`supp:thm1`, Mirarab et al. 2014, Supplement, Section 1).
ASTRAL runs in `O(n²kx²)` time: with `x` bipartitions in `𝒳`, `k ≥ 1` binary gene trees and `n`
species, step 1 takes at most `6nx²` operations and yields at most `6x²` allowed tripartitions, the
gene trees have at most `kn` tripartitions, step 3 takes at most `6x²` operations, and the total is
at most `18 n² k x²`. -/
theorem supp_theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    tripartitionOperations (sides 𝒳) ≤ 6 * Fintype.card X * #𝒳 ^ 2 ∧
      #(allowedTripartitions (sides 𝒳)) ≤ 6 * #𝒳 ^ 2 ∧
      ∑ i, #(vertices (𝒯 i)) ≤ k * Fintype.card X ∧
      recursionOperations (sides 𝒳) ≤ 6 * #𝒳 ^ 2 ∧
      astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * k * #𝒳 ^ 2 := by
  set n := Fintype.card X with hn_def
  set x := #𝒳 with hx_def
  have hc : #(sides 𝒳) ≤ 2 * x := card_sides_le h𝒳
  have hci : #(insert univ (sides 𝒳)) ≤ 2 * x + 1 := (card_insert_le _ _).trans (by omega)
  have hprod : #((insert univ (sides 𝒳)) ×ˢ (sides 𝒳)) ≤ 6 * x ^ 2 := by
    rw [card_product]
    calc #(insert univ (sides 𝒳)) * #(sides 𝒳) ≤ (2 * x + 1) * (2 * x) := Nat.mul_le_mul hci hc
      _ ≤ 6 * x ^ 2 := by nlinarith
  have h1 : tripartitionOperations (sides 𝒳) ≤ 6 * n * x ^ 2 := by
    unfold tripartitionOperations
    calc n * #((insert univ (sides 𝒳)) ×ˢ (sides 𝒳)) ≤ n * (6 * x ^ 2) := Nat.mul_le_mul_left _ hprod
      _ = 6 * n * x ^ 2 := by ring
  have h2 : #(allowedTripartitions (sides 𝒳)) ≤ 6 * x ^ 2 :=
    (card_le_card (filter_subset _ _)).trans hprod
  have h3 : ∑ i, #(vertices (𝒯 i)) ≤ k * n := by
    calc ∑ i, #(vertices (𝒯 i)) ≤ ∑ _i : Fin k, n := sum_le_sum fun i _ => card_vertices_le (h𝒯 i)
      _ = k * n := by simp
  have h4 : recursionOperations (sides 𝒳) ≤ 6 * x ^ 2 := by
    unfold recursionOperations
    calc ∑ A ∈ insert univ (sides 𝒳), #((sides 𝒳).filter fun A' => A' ⊂ A)
        ≤ ∑ _A ∈ insert univ (sides 𝒳), #(sides 𝒳) := sum_le_sum fun A _ => card_filter_le _ _
      _ = #((insert univ (sides 𝒳)) ×ˢ (sides 𝒳)) := by rw [sum_const, smul_eq_mul, card_product]
      _ ≤ 6 * x ^ 2 := hprod
  refine ⟨h1, h2, h3, h4, ?_⟩
  have htot : astralOperations 𝒯 (sides 𝒳) ≤ 6 * n * x ^ 2 + n * (6 * x ^ 2 * (k * n)) + 6 * x ^ 2 := by
    unfold astralOperations weightOperations
    exact add_le_add (add_le_add h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3))) h4
  rcases Nat.eq_zero_or_pos x with hx | hx
  · rw [hx] at htot ⊢
    simpa using htot
  · -- a bipartition has a species
    obtain ⟨b, hb⟩ := card_pos.1 hx
    obtain ⟨A, ⟨a, -⟩, -, -⟩ := h𝒳 b hb
    have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨a⟩
    have hnk : n ≤ n ^ 2 * k := by nlinarith
    have hnk' : 1 ≤ n ^ 2 * k := by nlinarith
    calc astralOperations 𝒯 (sides 𝒳) ≤ 6 * n * x ^ 2 + n * (6 * x ^ 2 * (k * n)) + 6 * x ^ 2 := htot
      _ ≤ 6 * (n ^ 2 * k) * x ^ 2 + n * (6 * x ^ 2 * (k * n)) + 6 * (n ^ 2 * k) * x ^ 2 := by
        gcongr
        · nlinarith
      _ = 18 * n ^ 2 * k * x ^ 2 := by ring

/-- A binary tree on `n` species has at most `2(2n - 3)` sides. -/
theorem card_le_of_isBinaryTree {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    #T ≤ 2 * (2 * Fintype.card X - 3) := by
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
    exact (counts_card_unroot hH hX).le
  · rw [eq_empty_of_card_lt_two (by omega) hT.isUnrootedTree, card_empty]
    exact Nat.zero_le _

/-- In default mode, there are at most `(2n - 3) k` bipartitions: each has a side avoiding a given
species, and half of the sides of a binary tree do. -/
theorem card_defaultBipartitions_le {k : ℕ} (𝒯 : Fin k → Finset (Finset X))
    (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) :
    #(defaultBipartitions 𝒯) ≤ (2 * Fintype.card X - 3) * k := by
  have hU : ∀ i, IsUnrootedTree (𝒯 i) := fun i => (h𝒯 i).isUnrootedTree
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨r⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    have hsub : defaultBipartitions 𝒯 ⊆
        ((univ.biUnion fun i => (𝒯 i).filter fun A => r ∉ A)).image bipartition := by
      intro b hb
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hb
      obtain ⟨i, -, hAi⟩ := mem_biUnion.1 hA
      by_cases hr : r ∈ A
      · refine mem_image.2 ⟨Aᶜ, mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨(hU i).compl_mem hAi,
          by simpa using hr⟩⟩, ?_⟩
        simp [bipartition, pair_comm]
      · exact mem_image.2 ⟨A, mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨hAi, hr⟩⟩, rfl⟩
    calc #(defaultBipartitions 𝒯) ≤ #((univ.biUnion fun i => (𝒯 i).filter fun A => r ∉ A)) :=
          (card_le_card hsub).trans card_image_le
      _ ≤ ∑ i, #((𝒯 i).filter fun A => r ∉ A) := card_biUnion_le
      _ = ∑ _i : Fin k, (2 * Fintype.card X - 3) :=
          sum_congr rfl fun i _ => card_filter_notMem (h𝒯 i) hX r
      _ = (2 * Fintype.card X - 3) * k := by simp [mul_comm]
  · have : defaultBipartitions 𝒯 = ∅ := by
      unfold defaultBipartitions
      refine image_eq_empty.2 (eq_empty_of_forall_notMem fun A hA => ?_)
      obtain ⟨i, -, hAi⟩ := mem_biUnion.1 hA
      rw [eq_empty_of_card_lt_two (by omega) (hU i)] at hAi
      exact notMem_empty A hAi
    rw [this, card_empty]
    exact Nat.zero_le _

/-- **Corollary 1 of the supplement** (`supp:cor1`, Mirarab et al. 2014, Supplement, Section 1). In
default mode, `X*` contains only the distinct clades of the input gene trees, so that it has at most
`2(2n - 3)k` members, and ASTRAL runs in `O(n⁴k³)` time: at most `72 n⁴ k³` operations. -/
theorem supp_corollary1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) :
    sides (defaultBipartitions 𝒯) = univ.biUnion 𝒯 ∧
      #(sides (defaultBipartitions 𝒯)) ≤ 2 * (2 * Fintype.card X - 3) * k ∧
      astralOperations 𝒯 (sides (defaultBipartitions 𝒯)) ≤ 72 * Fintype.card X ^ 4 * k ^ 3 := by
  have hU : ∀ i, IsUnrootedTree (𝒯 i) := fun i => (h𝒯 i).isUnrootedTree
  have h𝒳 := isBipartition_of_mem_defaultBipartitions hU
  have hside := sides_defaultBipartitions 𝒯 hU
  refine ⟨hside, ?_, ?_⟩
  · rw [hside]
    calc #(univ.biUnion 𝒯) ≤ ∑ i, #(𝒯 i) := card_biUnion_le
      _ ≤ ∑ _i : Fin k, 2 * (2 * Fintype.card X - 3) :=
          sum_le_sum fun i _ => card_le_of_isBinaryTree (h𝒯 i)
      _ = 2 * (2 * Fintype.card X - 3) * k := by simp [mul_comm]
  · have hx := card_defaultBipartitions_le 𝒯 h𝒯
    have hx' : #(defaultBipartitions 𝒯) ≤ 2 * Fintype.card X * k :=
      hx.trans (Nat.mul_le_mul_right _ (by omega))
    calc astralOperations 𝒯 (sides (defaultBipartitions 𝒯))
        ≤ 18 * Fintype.card X ^ 2 * k * #(defaultBipartitions 𝒯) ^ 2 :=
          (supp_theorem1 𝒯 h𝒯 hk h𝒳).2.2.2.2
      _ ≤ 18 * Fintype.card X ^ 2 * k * (2 * Fintype.card X * k) ^ 2 := by gcongr
      _ = 72 * Fintype.card X ^ 4 * k ^ 3 := by ring

/-- **Theorem 1, its running time** (`thm1:time`, Mirarab et al. 2014, Section 2). ASTRAL runs in
`O(n²x²k)` time: at most `18 n² x² k` operations, for `k ≥ 1` binary gene trees. -/
theorem theorem1_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * #𝒳 ^ 2 * k :=
  (supp_theorem1 𝒯 h𝒯 hk h𝒳).2.2.2.2.trans (le_of_eq (by ring))

/-- **Theorem 1, the default mode** (`thm1:default`, Mirarab et al. 2014, Section 2). If `𝒳` is the
set of bipartitions from the gene trees, then `x = O(nk)` (at most `2nk`), and ASTRAL runs in
`O(n⁴k³)` time (at most `72 n⁴ k³` operations), for `k ≥ 1` binary gene trees. -/
theorem theorem1_default {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) :
    #(defaultBipartitions 𝒯) ≤ 2 * Fintype.card X * k ∧
      astralOperations 𝒯 (sides (defaultBipartitions 𝒯)) ≤ 72 * Fintype.card X ^ 4 * k ^ 3 :=
  ⟨(card_defaultBipartitions_le 𝒯 h𝒯).trans (Nat.mul_le_mul_right _ (by omega)),
    (supp_corollary1 𝒯 h𝒯 hk).2.2⟩

end Astral
