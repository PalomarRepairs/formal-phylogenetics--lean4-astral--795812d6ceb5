module

public import Astral.External.LafondScornavacca2019.Reduction
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sum

/-!
# The threshold of the reduction, in closed form

Lafond and Scornavacca (Theor. Comput. Sci. 769 (2019), Section 3) define the threshold through
`K_wz = 6m|B(T)|`, where `B(T)` is the set of quartet trees of a gene tree with two leaves of `W`
or two of `Z` (`bCount`). A binary tree displays one quartet tree on each set of four leaves
(`Phylogenetics.IsBinaryTree.exists_displays`, `Phylogenetics.IsUnrootedTree.displays_unique`), so
`|B(T)|` counts the sets of four leaves with two leaves of `W` or two of `Z`: choosing `a` of the
`n` elements, `b` of the `N` leaves of `W` and `c` of the `N` leaves of `Z`, with `a + b + c = 4`
and `b ≥ 2` or `c ≥ 2` (`bCount_eq`). The closed form makes the threshold computable in polynomial
time, as the source's Theorem 1 asserts of the construction ("It is straightforward to see that the
construction of `T` from `S` and `C` can be carried out in polynomial time").
-/

@[expose] public noncomputable section

namespace External.LafondScornavacca2019

open Finset Phylogenetics
open scoped Classical

variable {n N : ℕ}

/-- `|B(T)|` in closed form: the sets of four leaves with two leaves of `W` or two of `Z`. -/
def bFormula (n N : ℕ) : ℕ :=
  2 * n.choose 2 * N.choose 2 + 2 * n * N * N.choose 2 + N.choose 2 * N.choose 2 +
    2 * n * N.choose 3 + 2 * N * N.choose 3 + 2 * N.choose 4

/-- A set of leaves, as its elements, its leaves of `W` and its leaves of `Z`. -/
def splitLeaves : Finset (Leaf n N) ≃ Finset (Fin n) × Finset (Fin N) × Finset (Fin N) where
  toFun q := (q.toLeft, q.toRight.toLeft, q.toRight.toRight)
  invFun p := p.1.disjSum (p.2.1.disjSum p.2.2)
  left_inv q := by simp only [toLeft_disjSum_toRight]
  right_inv p := by simp only [toLeft_disjSum, toRight_disjSum]

theorem card_splitLeaves_symm (p : Finset (Fin n) × Finset (Fin N) × Finset (Fin N)) :
    #(splitLeaves.symm p) = #p.1 + #p.2.1 + #p.2.2 := by
  simp only [splitLeaves, Equiv.coe_fn_symm_mk, card_disjSum, add_assoc]

theorem card_splitLeaves_symm_inter_wSet (p : Finset (Fin n) × Finset (Fin N) × Finset (Fin N)) :
    #(splitLeaves.symm p ∩ wSet) = #p.2.1 := by
  have : splitLeaves.symm p ∩ wSet = p.2.1.image wl := by
    ext b
    rcases b with x | i | j <;> simp [splitLeaves, wSet]
  rw [this, card_image_of_injective _ fun _ _ h => by simpa using h]

theorem card_splitLeaves_symm_inter_zSet (p : Finset (Fin n) × Finset (Fin N) × Finset (Fin N)) :
    #(splitLeaves.symm p ∩ zSet) = #p.2.2 := by
  have : splitLeaves.symm p ∩ zSet = p.2.2.image zl := by
    ext b
    rcases b with x | i | j <;> simp [splitLeaves, zSet]
  rw [this, card_image_of_injective _ fun _ _ h => by simpa using h]

/-- The quartet trees that a binary tree displays correspond to their sets of four taxa. -/
theorem card_displays_eq {X : Type*} [Fintype X] [DecidableEq X] {T : Finset (Finset X)}
    (hT : IsBinaryTree T) (P : Finset X → Prop) [DecidablePred P] :
    #(univ.filter fun s : QuartetTree X => Displays T s ∧ P s.taxa) =
      #(univ.filter fun q : Finset X => #q = 4 ∧ P q) := by
  refine card_bij (fun s _ => s.taxa) (fun s hs => ?_) (fun s hs s' hs' h => ?_) fun q hq => ?_
  · simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨QuartetTree.card_taxa s, hs.2⟩
  · simp only [mem_filter, mem_univ, true_and] at hs hs'
    exact hT.isUnrootedTree.displays_unique hs.1 hs'.1 h
  · simp only [mem_filter, mem_univ, true_and] at hq ⊢
    obtain ⟨s, hs, hd⟩ := hT.exists_displays hq.1
    rw [mem_treesOn] at hs
    exact ⟨s, ⟨hd, hs ▸ hq.2⟩, hs⟩

/-- A sum over the subsets of `Fin k` of a function of their sizes that vanishes from size `5`. -/
theorem sum_finset_fin_card (k : ℕ) (f : ℕ → ℕ) (hf : ∀ a, 5 ≤ a → f a = 0) :
    ∑ E : Finset (Fin k), f #E = ∑ a ∈ range 5, k.choose a * f a := by
  rw [← powerset_univ, sum_powerset_apply_card, card_univ, Fintype.card_fin]
  simp only [smul_eq_mul]
  have h1 : ∑ a ∈ range (k + 1), k.choose a * f a = ∑ a ∈ range (k + 5), k.choose a * f a :=
    sum_subset (range_subset_range.2 (by omega)) fun a ha hn => by
      simp only [mem_range, not_lt] at ha hn
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have h2 : ∑ a ∈ range 5, k.choose a * f a = ∑ a ∈ range (k + 5), k.choose a * f a :=
    sum_subset (range_subset_range.2 (by omega)) fun a ha hn => by
      simp only [mem_range, not_lt] at ha hn
      rw [hf a hn, mul_zero]
  rw [h1, h2]

/-- **`|B(T)|` in closed form.** -/
theorem bCount_eq (hN : 0 < N) : bCount n N = bFormula n N := by
  have hT := isBinaryTree_tree (n := n) (N := N) hN (pos := fun x : Fin n => (x : ℕ))
    (fun x y h => Fin.ext h)
  rw [bCount]
  have h := card_displays_eq hT fun q => 2 ≤ #(q ∩ wSet) ∨ 2 ≤ #(q ∩ zSet)
  simp only [IsB] at h ⊢
  rw [h, card_eq_sum_ones, sum_filter, ← Equiv.sum_comp splitLeaves.symm]
  simp only [card_splitLeaves_symm, card_splitLeaves_symm_inter_wSet,
    card_splitLeaves_symm_inter_zSet, Fintype.sum_prod_type]
  have s3 : ∀ e w : ℕ, ∑ Z : Finset (Fin N),
      (if e + w + #Z = 4 ∧ (2 ≤ w ∨ 2 ≤ #Z) then 1 else 0) =
        ∑ c ∈ range 5, N.choose c * (if e + w + c = 4 ∧ (2 ≤ w ∨ 2 ≤ c) then 1 else 0) :=
    fun e w => sum_finset_fin_card N (fun c => if e + w + c = 4 ∧ (2 ≤ w ∨ 2 ≤ c) then 1 else 0)
      fun a ha => ite_eq_right (by omega)
  simp only [s3]
  have s2 : ∀ e : ℕ, ∑ W : Finset (Fin N), ∑ c ∈ range 5,
      N.choose c * (if e + #W + c = 4 ∧ (2 ≤ #W ∨ 2 ≤ c) then 1 else 0) =
        ∑ b ∈ range 5, N.choose b * ∑ c ∈ range 5,
          N.choose c * (if e + b + c = 4 ∧ (2 ≤ b ∨ 2 ≤ c) then 1 else 0) :=
    fun e => sum_finset_fin_card N (fun b => ∑ c ∈ range 5,
      N.choose c * (if e + b + c = 4 ∧ (2 ≤ b ∨ 2 ≤ c) then 1 else 0))
      fun a ha => sum_eq_zero fun c _ => by rw [ite_eq_right (by omega), mul_zero]
  simp only [s2]
  rw [sum_finset_fin_card n (fun a => ∑ b ∈ range 5, N.choose b * ∑ c ∈ range 5,
      N.choose c * (if a + b + c = 4 ∧ (2 ≤ b ∨ 2 ≤ c) then 1 else 0))
      fun a ha => sum_eq_zero fun b _ => by
        rw [sum_eq_zero fun c _ => by rw [ite_eq_right (by omega), mul_zero], mul_zero]]
  simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right]
  norm_num
  unfold bFormula
  ring

end External.LafondScornavacca2019
