module

public import AndreevSieveInduction

/-! # Returning to the square logarithm

The threshold q² guarantees log m − log q ≥ log q. The multiplier
which changes the shifted weight back to (log m)²/m decreases on
this interval. Its initial value cancels thirty logarithmic factors
in the discrepancy bound.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower.Sieve
open Finset

def changeWeight (k i : ℕ) := (1 + logStep k / height k i)^2 / height k i ^ 30

variable {k i j n Z : ℕ}

theorem square_large (k : ℕ) : step k ≤ step k ^ 2 := Nat.le_self_pow (by decide) _

theorem square_log (k : ℕ) : ell (step k ^ 2) = 2 * logStep k := by
  rw [ell, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, logStep]

theorem square_high (le : step k ^ 2 ≤ i) : logStep k ≤ height k i := by
  have high := height_mono k le
  unfold height at high ⊢
  rw [square_log] at high
  linarith only [high]

theorem logStep_pos (k : ℕ) : 0 < logStep k := zero_lt_one.trans_le (logStep_one k)

theorem above (le : step k ^ 2 ≤ i) : 0 < height k i :=
  (logStep_pos k).trans_le (square_high le)

theorem change_pos (le : step k ^ 2 ≤ i) : 0 ≤ changeWeight k i :=
  div_nonneg (sq_nonneg _) (pow_nonneg (above le).le _)

theorem change_dec (le : step k ^ 2 ≤ i) (hi : i ≤ j) :
    changeWeight k j ≤ changeWeight k i := by
  have inc := height_mono k hi
  have pos := above le
  have low := div_nonneg (logStep_pos k).le (pos.le.trans inc)
  have bd := div_le_div_of_nonneg_left (logStep_pos k).le pos inc
  exact div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ (add_nonneg zero_le_one low) (add_le_add_right bd 1) 2)
    (pow_pos pos _) (pow_le_pow_left₀ pos.le inc 30)

theorem change_bound (le : step k ^ 2 ≤ i) :
    changeWeight k i ≤ 4 / logStep k ^ 30 := by
  have pos := above le
  have low := div_nonneg (logStep_pos k).le pos.le
  have high := (div_le_one pos).mpr (square_high le)
  have h : (1 + logStep k / height k i)^2 ≤ 4 :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one low)
      (show 1 + logStep k / height k i ≤ 2 by linarith only [high]) 2).trans (by norm_num)
  exact div_le_div₀ (by norm_num) h (pow_pos (logStep_pos k) _)
    (pow_le_pow_left₀ (logStep_pos k).le (square_high le) _)

theorem change_eq (le : step k ^ 2 ≤ i) :
    changeWeight k i * weight k i = ell i ^ 2 / i := by
  have pos := above le
  have eq : (1 + logStep k / height k i) * height k i = ell i := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ pos.ne',height]
    ring
  rw [changeWeight,weight,show height k i ^ 32 = height k i ^ 30 * height k i ^ 2
    from pow_add _ 30 2, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (pow_pos pos 30).ne',
    ← mul_pow, eq]

theorem mass_start (Y n : ℕ) (a : GroupAt k) :
    classCount k * logarithmicSum Y n a = mass Y a (fun i => ell i ^ 2 / i) 0 n := by
  have same : Icc 1 n = Ioc 0 n := by ext i; rw [mem_Icc,mem_Ioc]; rfl
  unfold logarithmicSum harmonic progression mass
  rw [same, sum_filter, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold term keep coefficient classCount ell
  by_cases co : i.Coprime Y.factorial <;> by_cases eq : (i : ZMod (step k)) = a.val <;>
    simp [co,eq]

theorem mass_square (le : step k ^ 2 ≤ n) (a : GroupAt k) :
    classCount k * logarithmicSum (step k ^ 2) n a =
      mass (step k ^ 2) a (fun i => changeWeight k i * weight k i) (step k ^ 2) n := by
  let Y := step k ^ 2
  have zero := (mass_start Y Y a).symm
  rw [logarithmicSum_zero a le_rfl,mul_zero] at zero
  rw [mass_start]
  unfold mass at zero ⊢
  rw [split_sum _ (Nat.zero_le Y) le, zero, zero_add]
  apply sum_congr rfl
  intro i hi
  have eq := change_eq (k := k) (mem_Ioc.mp hi).1.le
  simp only [term,eq]

def finalConstant (Z : ℕ) := 4 * (constant * 8^Z) * 3^32

theorem final_pos (Z : ℕ) : 0 ≤ finalConstant Z := by
  unfold finalConstant
  have := constant_pos
  positivity

theorem cancel_powers (Z k : ℕ) :
    4 / logStep k ^ 30 * budget Z (step k ^ 2) ≤ finalConstant Z * logStep k ^ 2 := by
  have pos := logStep_pos k
  have size : 1 + ell (step k ^ 2) ≤ 3 * logStep k := by
    rw [square_log]
    linarith only [logStep_one k]
  have low := add_nonneg zero_le_one (ell_pos (step k ^ 2))
  have bd : budget Z (step k ^ 2) ≤ constant * 8^Z * (3 * logStep k)^32 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (min_le_right _ _))
        constant_pos) (pow_le_pow_left₀ low size _) (pow_nonneg low _)
      (mul_nonneg constant_pos (by positivity))
  apply (mul_le_mul_of_nonneg_left bd (div_nonneg (by norm_num) (pow_nonneg pos.le _))).trans_eq
  rw [finalConstant, div_mul_eq_mul_div, div_eq_iff (pow_pos pos 30).ne', mul_pow]
  ring

theorem square_bound (far : 1000 ≤ ell Z) (n : ℕ) (a b : GroupAt k) :
    |classCount k * logarithmicSum (step k ^ 2) n a -
      classCount k * logarithmicSum (step k ^ 2) n b| ≤ finalConstant Z * logStep k ^ 2 := by
  rcases le_total n (step k ^ 2) with small | le
  · rw [logarithmicSum_zero a small,logarithmicSum_zero b small,sub_self,abs_zero]
    exact mul_nonneg (final_pos Z) (sq_nonneg _)
  rw [mass_square le, mass_square le]
  have large := square_large k
  have init := uniform far k _ ((step_large k).le.trans large)
  exact (weighted init (budget_pos _ _) (changeWeight k) large le _
    (fun _ hi => change_pos hi.le) (fun i hi => change_dec hi.le (Nat.le_succ i))
    (change_bound (Nat.le_succ _)) a b).trans (cancel_powers Z k)

end Andreev.Tower.Sieve
end
