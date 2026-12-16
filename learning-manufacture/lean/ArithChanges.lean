module

public import ArithTrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Averaging a fair bit preserves every coordinate oscillation bound and
costs the sharp two-point exponential factor. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Function
variable {J : Type} [Fintype J] [DecidableEq J] {B : ℝ}

theorem pair_exp (g : Bool → ℝ) (h : |g true-g false| ≤ B) (t : ℝ) :
    (𝔼 b, Real.exp (t*g b)) ≤ Real.exp (t^2*B^2/8) * Real.exp (t*(𝔼 b, g b)) := by
  let d := t*(g true-g false)/2
  have he : (𝔼 b, Real.exp (t*g b)) = Real.cosh d * Real.exp (t*(𝔼 b, g b)) := by
    simp [expect_eq_sum_div_card,Real.cosh_eq]
    rw [div_mul_eq_mul_div,add_mul,← Real.exp_add,← Real.exp_add]
    unfold d
    congr 3 <;> ring
  rw [he]
  refine mul_le_mul_of_nonneg_right ((Real.cosh_le_exp_half_sq d).trans
    (Real.exp_le_exp.mpr ?_)) (by positivity)
  have he' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he'
  unfold d
  nlinarith only [mul_le_mul_of_nonneg_left he' (sq_nonneg t)]

def BoundedChanges (B : ℝ) (f : (J → Bool) → ℝ) :=
  ∀ i x, |f (update x i true)-f (update x i false)| ≤ B

def smooth (i : J) (f : (J → Bool) → ℝ) (x : J → Bool) := 𝔼 a, f (update x i a)

omit [Fintype J] in
theorem smooth_same (f : (J → Bool) → ℝ) (i : J) (x : J → Bool) (a : Bool) :
    smooth i f (update x i a) = smooth i f x := by simp [smooth]

omit [Fintype J] in
theorem smooth_bound {f : (J → Bool) → ℝ} (hf : BoundedChanges B f) (i : J) :
    BoundedChanges B (smooth i f) := by
  intro j x
  by_cases h : j = i
  · rw [h,smooth_same,smooth_same,sub_self,abs_zero]
    exact (abs_nonneg _).trans (hf i x)
  unfold smooth
  simp_rw [update_comm h,← expect_sub_distrib]
  exact (avg_abs_le _).trans ((expect_le_expect (fun _ _ => hf _ _)).trans
    (Fintype.expect_const _).le)

end Arithmetic
