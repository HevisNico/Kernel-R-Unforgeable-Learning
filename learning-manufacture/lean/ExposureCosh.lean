module

public import ExposureComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Extract a single even moment from a two-sided exponential estimate.
The argument keeps the coefficient 4 exp(1) from the weighted count lemma. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {X J Y O : Type} [Fintype X] [Fintype J] [Fintype Y] [Nonempty Y]
  {t : ℕ} {μ ν : ℝ}

theorem even_term (x : ℝ) (t : ℕ) :
    x^(2*t) ≤ Real.cosh x * (2*(t:ℝ))^(2*t) := by
  have he := le_hasSum (Real.hasSum_cosh x) t (fun j _ => by
    rw [pow_mul]; positivity)
  have hc : ((2*t).factorial:ℝ) ≤ (2*(t:ℝ))^(2*t) := by
    exact_mod_cast Nat.factorial_le_pow (2*t)
  exact ((div_le_iff₀ (by positivity)).mp he).trans
    (mul_le_mul_of_nonneg_left hc (Real.cosh_pos _).le)

theorem moment_of_cosh {S : X → ℝ} (ht : 0 < t) (hm : 0 < μ)
    (h : (𝔼 x, Real.cosh (Real.sqrt (t/μ)*S x)) ≤ Real.exp t) :
    (𝔼 x, S x ^ (2*t)) ≤ (4 * Real.exp 1 * t * μ)^t := by
  let θ := Real.sqrt (t/μ)
  have hh : θ^2 = (t:ℝ)/μ := Real.sq_sqrt (by positivity)
  have hb : (𝔼 x, (θ*S x)^(2*t)) ≤ Real.exp t * (2*(t:ℝ))^(2*t) :=
    (expect_le_expect (fun x _ => even_term _ _)).trans (by
      rw [← expect_mul]; exact mul_le_mul_of_nonneg_right h (by positivity))
  simp only [mul_pow θ,← mul_expect] at hb
  apply le_of_mul_le_mul_left _ (show 0 < θ^(2*t) by unfold θ; positivity)
  refine hb.trans_eq ?_
  rw [pow_mul,pow_mul,hh,← one_mul (Real.exp t)]
  have he : Real.exp t = Real.exp 1 ^ t := by rw [← Real.exp_nat_mul,mul_one]
  rw [he,one_mul,← mul_pow,← mul_pow]
  congr 1
  field_simp
  ring

theorem Centered.moment {u : O → Y → ℝ} (h : Centered u ν) (b : J → O)
    (ht : 0 < t) (ht' : (t:ℝ) ≤ Fintype.card J * ν) :
    (𝔼 f : J → Y, (∑ j, u (b j) (f j))^(2*t)) ≤
      (4 * Real.exp 1 * t * (Fintype.card J * ν))^t := by
  let μ := (Fintype.card J:ℝ) * ν
  have hm : 0 < μ := lt_of_lt_of_le (by positivity) ht'
  let θ := Real.sqrt (t/μ)
  have hs : |θ| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one,div_le_one hm]
    exact ht'
  have he : (Fintype.card J:ℝ) * (ν*θ^2) = t := by
    rw [← mul_assoc,Real.sq_sqrt (by positivity)]
    exact mul_div_cancel₀ _ hm.ne'
  have hf := h.product b hs
  have hg := h.product b (show |-θ| ≤ 1 by rw [abs_neg]; exact hs)
  rw [he] at hf
  rw [neg_sq,he] at hg
  refine moment_of_cosh ht hm ?_
  simp only [Real.cosh_eq,← expect_div,expect_add_distrib,← neg_mul]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((add_le_add hf hg).trans_eq (by ring))

end Exposure
