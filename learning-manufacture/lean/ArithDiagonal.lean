module

public import ArithSimultaneous

/-! Independent signs keep exactly the terms indexed by the same cylinder.
The pointwise bound depends only on the active weights. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {C : Type} [Fintype C] [DecidableEq C]

def signedSum (v : C → ℝ) (σ : C → F) := ∑ i, sign (σ i) * v i

theorem signs_orthogonal (i j : C) :
    (𝔼 σ : C → F, sign (σ i)*sign (σ j)) = if i = j then 1 else 0 := by
  simp_rw [← sign_add]
  by_cases h : i = j
  · subst j
    simp [double_zero,sign_zero]
  rw [ite_eq_right h]
  apply cancel_sign (g := fun σ : C → F => σ i + σ j) (fun k => if i = k then 1 else 0)
  intro x
  simp [h,add_right_comm]

theorem diagonal (v w : C → ℝ) :
    (𝔼 σ : C → F, signedSum v σ * signedSum w σ) = ∑ i, v i * w i := by
  have he (σ : C → F) (i j) :
      sign (σ i)*v i*(sign (σ j)*w j) = sign (σ i)*sign (σ j)*(v i*w j) := by ring
  simp only [signedSum,sum_mul,mul_sum,he,← Exposure.sum_avg,← expect_mul,signs_orthogonal]
  simp

omit [DecidableEq C] in
theorem signed_unit {v : C → ℝ} {a : ℝ} (h : ∑ i, |v i| ≤ a) (σ : C → F) :
    |signedSum v σ| ≤ a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul,abs_sign,one_mul] using h

end Arithmetic
