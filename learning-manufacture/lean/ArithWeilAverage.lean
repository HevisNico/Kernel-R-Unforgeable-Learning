module

public import ArithWeilQuadraticNorm

/-! Average the complete sum over translations preserving its phase, then use a uniform bound on the inner sums. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


variable {K : Type} [Field K] [Fintype K]

theorem average (w f : K → ℂ) (u : K → K) (B : ℝ)
    (hw : ∀ x, ‖w x‖ = 1) (he : ∀ x z, w (u z+x) = w x)
    (hb : ∀ x, ‖∑ z, f (u z+x)‖ ≤ B) :
    ‖∑ x, w x * f x‖ ≤ B := by
  have hh : (∑ x, w x * ∑ z, f (u z+x)) =
      (Fintype.card K:ℂ) * ∑ x, w x * f x := by
    simp only [mul_sum]
    rw [sum_comm]
    have hs (z) : (∑ x, w x * f (u z+x)) = ∑ x, w x * f x := by
      exact Fintype.sum_equiv (Equiv.addLeft (u z)) _ _ (by intro x; simp [he])
    simp_rw [hs]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_sum]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card K by positivity)
  have hc : ‖(Fintype.card K:ℂ)‖ = (Fintype.card K:ℝ) := by simp
  rw [← hc,← norm_mul,← hh,hc]
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun x _ => show ‖w x * ∑ z, f (u z+x)‖ ≤ B by
      rw [norm_mul,hw,one_mul]; exact hb x)

end Arithmetic.Weil
