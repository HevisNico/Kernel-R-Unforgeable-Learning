module

public import ArithShiftCancellation

/-! Squaring a mixed sum expresses it as a weighted sum of complete
autocorrelations. The additive frequency disappears from each inner sum. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (c : J → ZMod p)

theorem square_bound (ψ : AddChar (ZMod p) ℂ) :
    ‖∑ x : ZMod p, ψ x * (factors c x : ℂ)‖^2 ≤ ∑ h, |overlap c h| := by
  let G := fun x => ψ x * (factors c x : ℂ)
  have he (x h) : conj (G x) * G (x+h) = ψ h * (↑(factors c x * factors c (x+h)) : ℂ) := by
    have hh : conj (ψ x) * ψ (x+h) = ψ h := by
      rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,neg_add_cancel_left]
    simp only [G,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    rw [mul_mul_mul_comm,hh]
  have hc : conj (∑ x, G x) * (∑ x, G x) = ∑ h, ψ h * (overlap c h : ℂ) := by
    rw [map_sum,sum_mul]
    simp only [overlap,Complex.ofReal_sum,mul_sum]
    rw [sum_comm (f := fun h x => ψ h * (↑(factors c x * factors c (x+h)) : ℂ))]
    apply sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y => conj (G x) * G y)]
    exact sum_congr rfl fun h _ => he x h
  have hn := norm_sum_le univ (fun h => ψ h * (overlap c h : ℂ))
  rw [← hc,norm_mul,RCLike.norm_conj,← sq] at hn
  simpa only [norm_mul,AddChar.norm_apply,one_mul,Complex.norm_real,Real.norm_eq_abs] using hn

end CharacterSum

end Arithmetic
