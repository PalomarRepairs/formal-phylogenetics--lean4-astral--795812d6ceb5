module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-!
# Pairs of elements of a finset, and `C(n, 2)`
-/

@[expose] public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- Two pairs are equal exactly when their elements agree in some order. -/
theorem pair_eq_pair_iff {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← coe_inj, coe_pair, coe_pair]
  exact Set.pair_eq_pair_iff

end Finset

namespace Nat

/-- `2 · C(n, 2) = n (n - 1)`. -/
theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

end Nat
