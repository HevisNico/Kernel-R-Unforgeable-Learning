module

public import AndreevPrimePowerTail
public import AndreevRoughSymmetry
public import Mathlib.NumberTheory.Chebyshev

/-! # The unweighted logarithmic first moment

Compare the divisor identity for log with its harmonic version.
The error in replacing integer quotients by real quotients is bounded
by the elementary Chebyshev estimate from Mathlib.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)

def ell (n : ℕ) := Real.log n
def unrestricted (m : ℕ) := vonMangoldt m / m
def retained (Y : ℕ) := coefficient Y (fun m => vonMangoldt m)
def onPrimes (Y : ℕ) := coefficient Y (primePart ell)

theorem log_increment {i : ℕ} (hi : 0 < i) :
    (i:ℝ) * (ell (i+1) - ell i) ≤ 1 := by
  have pos : 0 < (i:ℝ) := by exact_mod_cast hi
  have succ : 0 < ((i+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  rw [ell, ell, ← Real.log_div succ.ne' pos.ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos succ pos)) pos.le).trans
  rw [mul_sub, mul_div_cancel₀ _ pos.ne', Nat.cast_add, Nat.cast_one, mul_one]
  linarith

theorem log_sum_lower (n : ℕ) : (n:ℝ) * (ell n - 1) ≤ partialSum ell n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have inc : (n:ℝ) * (ell (n+1) - ell n) ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with eq|pos
      · simp [eq]
      · exact log_increment pos
    rw [partialSum, sum_Icc_succ_top (show 1 ≤ n+1 by omega), Nat.cast_succ]
    unfold partialSum at ih
    linarith only [ih,inc]

theorem log_sum_upper (n : ℕ) : partialSum ell n ≤ n * ell n := by
  have h := sum_le_sum (s := Icc 1 n) fun i hi => (show ell i ≤ ell n from
    Moments.log_rise (mem_Icc.mp hi).2)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  exact h

theorem psi_upper (n : ℕ) :
    partialSum (fun m => vonMangoldt m) n ≤ 7 * n := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have bd : Real.log 4 + 4 ≤ 7 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have eq : Ioc 0 n = Icc 1 n := by ext i; rw [mem_Ioc, mem_Icc]; rfl
  rw [Chebyshev.psi, Nat.floor_natCast, eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg _))

theorem unrestricted_bounds (n : ℕ) :
    ell n - 1 ≤ partialSum unrestricted n ∧ partialSum unrestricted n ≤ ell n + 7 := by
  rcases Nat.eq_zero_or_pos n with eq|pos
  · simp [eq, partialSum, ell]
  have np : 0 < (n:ℝ) := by exact_mod_cast pos
  have h := sum_bounds n (fun m => vonMangoldt m) ell
    (fun _ => vonMangoldt_sum) (fun _ => vonMangoldt_nonneg)
  constructor
  · exact (mul_le_mul_iff_right₀ np).mp ((log_sum_lower n).trans h.1)
  · apply (mul_le_mul_iff_right₀ np).mp
    apply h.2.trans
    linarith only [log_sum_upper n, psi_upper n]

theorem unrestricted_pos (n : ℕ) : 0 ≤ unrestricted n :=
  div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

theorem retained_pos (Y n : ℕ) : 0 ≤ retained Y n := by
  unfold retained coefficient
  split
  · exact unrestricted_pos _
  · exact le_rfl

theorem retained_le (Y n : ℕ) : retained Y n ≤ unrestricted n := by
  unfold retained coefficient
  split
  · exact le_rfl
  · exact unrestricted_pos _

theorem retained_upper (Y n : ℕ) : partialSum (retained Y) n ≤ ell n + 7 :=
  (show partialSum (retained Y) n ≤ partialSum unrestricted n from
    sum_le_sum fun i _ => retained_le _ _).trans (unrestricted_bounds n).2

end Andreev.Tower
end
