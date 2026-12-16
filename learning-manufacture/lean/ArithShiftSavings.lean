module

public import ArithShiftPanels
public import ArithDigitSaving

/-! Use blocks of sixty-four bits. The fourth-root saving then
pays for all sparse restrictions even at the largest permitted prime. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p d k b : ℕ}

def limit (b d : ℕ) := 3 * ((2:ℝ)^64)^(8*b) * (4*(64+1:ℝ))^d

theorem limit_le (b d : ℕ) : limit b d ≤ 2^(2+64*(8*b)+9*d) := by
  rw [limit,pow_add,pow_add,pow_mul (2:ℝ) 64,pow_mul (2:ℝ) 9]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

theorem slack (hb : 0 < b) (hs : 2^shiftBits k*b ≤ 64*d) :
    saving k b+520*b+9 ≤ 6*d := by
  have he : 16*(64*k+753) ≤ 2^shiftBits k := by
    refine le_trans ?_ (square_le_power (show 4 ≤ shiftBits k by unfold shiftBits; omega))
    unfold shiftBits
    nlinarith
  have hh := (Nat.mul_le_mul_right b he).trans hs
  unfold saving
  ring_nf at hh ⊢
  omega

theorem saving_le (hp : p ≤ 2^(65*d)) (hb : 0 < b) (hs : 2^shiftBits k*b ≤ 64*d) :
    cost p (64*d) b (2^(16*d)) (limit b d) ≤ 1/(2:ℝ)^saving k b := by
  have hh : (64:ℝ)*p/2^(16*d) ≤ 2^(6+49*d) := by
    rw [div_le_iff₀ (by positivity),← pow_add,add_assoc,
      show 49*d+16*d = 65*d by omega,pow_add]
    exact mul_le_mul (by norm_num) (by exact_mod_cast hp) (by positivity) (by positivity)
  let A := 2+64*(8*b)+9*d+(6+49*d)
  have he : limit b d*(64*p/2^(16*d))+16 ≤ 2^(A+1) := by
    have hu : (16:ℝ) ≤ 2^A :=
      (show (16:ℝ) = 2^4 by norm_num).le.trans
        (pow_le_pow_right₀ (by norm_num) (by unfold A; omega))
    rw [pow_succ,mul_two]
    exact add_le_add ((mul_le_mul (limit_le b d) hh (by positivity)
      (by positivity)).trans_eq (pow_add _ _ _).symm) hu
  rw [cost,Nat.cast_pow,Nat.cast_ofNat,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity)) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := slack hb hs
  unfold A
  omega

end CharacterSum

end Arithmetic
