module

public import ExposureResidualTime

/-! Separate the independent and sparse-bias contributions after the union
over all faces and all ordered quadruples of directions. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic

variable {n d j a c l t u : ℕ}

theorem fourth_dyadic (d t a : ℕ) (β : ℝ) :
    fourthCost (2^d) t β (1/2^a) =
      (2:ℝ)^(4*d+a*(2*t))*((512*Real.exp 1*t)^t/2^(d*t)+β) := by
  rw [fourthCost,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm 4 d,pow_mul,pow_mul,
    pow_mul,show 4*Real.exp 1*t*(128*2^d) = (512*Real.exp 1*t)*2^d by ring,mul_pow]
  rw [pow_mul (2:ℝ) a,pow_mul (2:ℝ) d t,pow_mul ((2:ℝ)^a)]
  simp only [mul_pow,div_pow,one_pow]
  field_simp
  ring

theorem fourth_rate (hd : d ≤ n) (hc : n ≤ d*2^c)
    (ht : 0 < t) (hl : 1536*t ≤ 2^l) (hu : 96*t ≤ 2^u)
    (h₁ : j+(c+2)*d+(4*d+a*(2*t))+l*t ≤ d*t)
    (h₂ : 2*(j+(c+2)*d+(4*d+a*(2*t))+u) ≤ n) :
    (n.choose d:ℝ)*fourthCost (2^d) t (beta (2^n) (32*t)) (1/2^a) ≤ 2/2^j := by
  have hp := beta_pos (n := 2^n) (m := 32*t) (by positivity) (by omega)
  have he : 512*Real.exp 1*t ≤ (2:ℝ)^l := by
    refine le_trans ?_ (show 1536*(t:ℝ) ≤ 2^l by exact_mod_cast hl)
    nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (Nat.cast_nonneg (α := ℝ) t)]
  rw [fourth_dyadic,le_div_iff₀ (by positivity),mul_comm _ ((2:ℝ)^j),← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (direction_count hd hc) (by positivity)) (by positivity))
      (by positivity)).trans ?_
  rw [← pow_add,← pow_add,mul_add]
  refine le_trans (add_le_add ?_ ?_) (by norm_num : (1:ℝ)+1 ≤ 2)
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)).trans ?_
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) h₁
  exact beta_bound (by omega : 3*(32*t) ≤ 2^u) h₂

end Exposure
