module

public import ArithRestriction
public import ArithLower

/-! Sixteen-bit windows suffice for the time bound. They cost at most
seven frequency bits each, leaving room for the interval rounding and the prime. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p d k b a : ℕ}

def digitLimit (b d : ℕ) := 3 * ((2:ℝ)^16)^(8*b) * (4*(16+1:ℝ))^d

theorem limit_upper (b d : ℕ) : digitLimit b d ≤ 2^(2+16*(8*b)+7*d) := by
  rw [digitLimit,pow_add,pow_add,pow_mul (2:ℝ) 16,pow_mul (2:ℝ) 7]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

theorem digit_margin (hb : 0 < b) (hs : 2^shiftBits k*b ≤ 16*d) :
    2*(saving k b+136*b+7) ≤ d := by
  have he : 32*(64*k+367) ≤ 2^shiftBits k := by
    refine le_trans ?_ (square_le_power (show 4 ≤ shiftBits k by unfold shiftBits; omega))
    unfold shiftBits
    nlinarith
  have hh := (Nat.mul_le_mul_right b he).trans hs
  unfold saving
  ring_nf at hh ⊢
  omega

theorem sqrt_cost (hp : p ≤ 2^(17*d)) (ha : 2*a+17*d ≤ 2*(16*d)) :
    (2:ℝ)^a*Real.sqrt p ≤ 2^(16*d) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,← pow_mul,mul_comm a,mul_comm (16*d)]
  refine (mul_le_mul_of_nonneg_left (show (p:ℝ) ≤ 2^(17*d) by exact_mod_cast hp)
    (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ha

theorem digit_saving (hp : p ≤ 2^(17*d)) (hp' : 1 ≤ p)
    (hb : 0 < b) (hs : 2^shiftBits k*b ≤ 16*d) :
    digitCost p (16*d) b (digitLimit b d) ≤ 1/(2:ℝ)^saving k b := by
  let q := 2+16*(8*b)+7*d
  have he : (1:ℝ) ≤ 2^q*Real.sqrt p := by
    have hh : (1:ℝ) ≤ Real.sqrt p :=
      Real.le_sqrt_of_sq_le (by simpa using (show (1:ℝ) ≤ p by exact_mod_cast hp'))
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hh
  have hL : digitLimit b d * (16*Real.sqrt p)+16 ≤ (2:ℝ)^5*2^q*Real.sqrt p := by
    have hh := mul_le_mul_of_nonneg_right (show digitLimit b d ≤ 2^q from limit_upper b d)
      (by positivity : 0 ≤ 16*Real.sqrt p)
    linarith only [hh,he]
  rw [digitCost,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm _ ((2:ℝ)^saving k b),← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans ?_
  rw [← mul_assoc,← pow_add,← pow_add,← pow_add]
  exact sqrt_cost hp (by have := digit_margin hb hs; unfold q; omega)

end Arithmetic
