module

public import ExposureResidualSize

/-! An explicit gate budget ensures the required exponential rarity for
both predictor classes. Unused gates can be filled arbitrarily. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {m s : ℕ} {ρ : ℝ}

theorem description_bits (hm : 2 ≤ m) (hs : 1 ≤ s) (hu : s ≤ 2^m) :
    2*descriptions m s ≤ 2^(10*m*s) := by
  have hp := Nat.lt_two_pow_self (n := m)
  have he : 2*m+s+2 ≤ 2^(2*m) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : m+2 ≤ 2*m))
    rw [pow_add]; omega
  have hb : s+2 ≤ 2^(2*m) := by omega
  have hc : 16*(2*m+s+2)^2 ≤ 2^(6*m) := by
    refine (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left he 2)).trans ?_
    rw [show 16 = 2^4 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd : m*(s+2)^2 ≤ 2^(6*m) := by
    refine (Nat.mul_le_mul hp.le (Nat.pow_le_pow_left hb 2)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul he (Nat.pow_le_pow_left hc s))
    (Nat.mul_le_mul hb (Nat.pow_le_pow_left hd s)))).trans ?_
  rw [← two_mul,← mul_assoc,show 2*2 = 2^2 by decide,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.le_mul_of_pos_right m hs]

theorem size_budget (hm : 2 ≤ m) (hs : 1 ≤ s) (hu : s ≤ 2^m)
    (hb : 40*(m:ℝ)*s ≤ 2^m*ρ^2) :
    2*(descriptions m s:ℝ) ≤ Real.exp (rate m ρ) := by
  have he : 2*(descriptions m s:ℝ) ≤ 2^(10*m*s) := by exact_mod_cast description_bits hm hs hu
  refine he.trans ((pow_le_pow_left₀ (by norm_num) two_le_exp _).trans ?_)
  rw [← Real.exp_nat_mul,Real.exp_le_exp,rate]
  push_cast
  linarith [show 0 ≤ (m:ℝ)*s by positivity]

end Exposure
