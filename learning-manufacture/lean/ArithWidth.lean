module

public import ArithRounding

/-! The exponent 70 pays for the state sequence and the four-direction
translation overhead. The second error term keeps the exact square root. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {S k r b n w : ℕ}

theorem program_scale (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ n)
    (hr : r = 2^(4*k)) (hb : b = n/2^shiftBits k) :
    4*r ≤ n ∧ 0 < b ∧ 2*(S*r) ≤ b := by
  have hp : 4*r ≤ n := by
    refine le_trans ?_ ((Nat.le_mul_of_pos_right _ hS).trans hn)
    rw [hr,show 4*2^(4*k) = 2^(2+4*k) by rw [pow_add]; rfl]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2*(S*r) ≤ b := by
    rw [hb,Nat.le_div_iff_mul_le (by positivity)]
    refine le_trans ?_ hn
    rw [hr,mul_comm S,← mul_assoc,← pow_succ',mul_right_comm,
      ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold shiftBits; omega))
  exact ⟨hp,(show 0 < 2*(S*r) by rw [hr]; positivity).trans_le he,he⟩

theorem states (hw : w ≤ 2^S) (hs : 2*(S*r) ≤ b) :
    (w:ℝ)^r*(1/2^b) ≤ 1/Real.sqrt ((2:ℝ)^b) := by
  have hu : ((w:ℝ)^r)^2 ≤ 2^b := by
    have hh : (w^r)^2 ≤ 2^b := by
      refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hw r) 2).trans ?_
      rw [← pow_mul,← pow_mul,← mul_assoc,mul_comm (S*r)]
      exact Nat.pow_le_pow_right (by decide) hs
    exact_mod_cast hh
  have he := Real.le_sqrt_of_sq_le hu
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

end Arithmetic
