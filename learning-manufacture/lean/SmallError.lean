module

public import SmallScale

/-! Absorb the union over colourings and the sum over records into dyadic errors. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

variable {a k l m n b S H w r : ℕ}

theorem sample_error (pn : 0 < n) (pa : 0 < a) (ra : r ≤ a)
    (rate : n ≤ 2^(depth k l)*m) :
    failure n r m (sampleSize k l a) ≤ ((2:ℝ)^(a+2))⁻¹ := by
  have v : (16:ℝ)*a ≤ mean n m (sampleSize k l a) := by
    rw [mean,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast (show 16*a*n ≤ sampleSize k l a*m by
      refine (Nat.mul_le_mul_left _ rate).trans_eq ?_
      rw [sampleSize,pow_add]; ring)
  have e : (↑(r+1+(a+2)) : ℝ) ≤ mean n m (sampleSize k l a) / 3 := by
    have d : (r:ℝ) ≤ a := by exact_mod_cast ra
    have p : (1:ℝ) ≤ a := by exact_mod_cast pa
    push_cast
    linarith
  rw [failure,← pow_succ,neg_div,Real.exp_neg,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  refine (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _).trans ?_
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.exp_le_exp.mpr e

theorem records_error (hw : w ≤ 2^S) (fit : (S+2*H)*r+(a+2) ≤ b) :
    ((w:ℝ)*(2^H*2^H))^r * ((2:ℝ)^b)⁻¹ ≤ ((2:ℝ)^(a+2))⁻¹ := by
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have z : (w:ℝ)*(2^H*2^H) ≤ 2^(S+2*H) := by
    rw [pow_add,two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) z r) (by positivity)).trans ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) fit

theorem half (a : ℕ) :
    ((2:ℝ)^(a+2))⁻¹ + ((2:ℝ)^(a+2))⁻¹ = ((2:ℝ)^(a+1))⁻¹ := by
  rw [pow_succ _ (a+1),mul_inv_rev]
  ring

end ProbeBounds.Time.Small
