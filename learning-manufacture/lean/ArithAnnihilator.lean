module

public import ArithFibres

/-! Count scalars annihilating the image by summing the same character
first over the field and then over the scalars. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {E I : Type} [Field E] [Fintype E] [Algebra F E] [DecidableEq I]

def annihilator (χ : Mask E) (L : E → E) := univ.filter (fun a => ∀ x, χ (a*L x) = 0)

theorem scalar_sum {χ : Mask E} (hχ : χ ≠ 0) (v : E) :
    ∑ a, sign (χ (a*v)) = if v = 0 then (Fintype.card E:ℝ) else 0 := by
  by_cases hv : v = 0
  · simp [hv,sign_zero]
  have hn : scale χ v ≠ 0 := by
    intro he
    apply hχ
    apply LinearMap.ext
    intro x
    have hh := DFunLike.congr_fun he (x/v)
    simpa [scale,mul_div_cancel₀ _ hv] using hh
  have he := cancel_mask hn
  rw [expect_eq_sum_div_card,card_univ,div_eq_zero_iff] at he
  rw [ite_eq_right hv]
  simpa only [scale,LinearMap.coe_mk,AddHom.coe_mk,mul_comm v] using
    he.resolve_right (by positivity)

theorem annihilator_card {χ : Mask E} (hχ : χ ≠ 0) (s : Finset I) (h : I → E) :
    (annihilator χ (roots s h)).card ≤ 2^s.card := by
  let L := roots s h
  have hu (a : E) : (𝔼 x, sign (χ (a*L x))) =
      if ∀ x, χ (a*L x) = 0 then (1:ℝ) else 0 := by
    split
    next he => simp [he,sign_zero]
    next he =>
      push Not at he
      obtain ⟨z,hz⟩ := he
      apply cancel_sign z
      intro x
      rw [show L (x+z) = L x + L z from roots_add _ _ _ _,mul_add,map_add,
        (cases_bit _).resolve_left hz]
  have he := sum_avg (fun a x => sign (χ (a*L x)))
  simp_rw [hu,scalar_sum hχ] at he
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,expect_eq_sum_div_card,
    ← sum_filter,sum_const,nsmul_eq_mul,card_univ,mul_div_cancel_right₀ _ (by positivity)] at he
  exact Nat.le_trans (le_of_eq (Nat.cast_injective (R := ℝ) he)) (root_fibres s h 0)

end Arithmetic
