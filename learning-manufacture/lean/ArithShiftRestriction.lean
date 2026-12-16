module

public import ArithShiftBound
public import ArithZeros

/-! Apply the fourth-root saving to every frequency in a digit
restriction and restore the square-at-zero convention. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p t : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {L : ℝ}

theorem restricted_sum [Nonempty J] (ht : 1024 ≤ t^2) (hp : (t^2)^2 ≤ p)
    (hj : Fintype.card J ≤ 16) {s : Finset (ZMod p)} {L : ℝ}
    (hs : Expansion s L) {c : J → ZMod p} (hc : Function.Injective c) :
    |∑ x ∈ s, factors c x| ≤ L*(64*p/t) := by
  obtain ⟨r,u,ψ,hu,he⟩ := hs
  have hh : (↑(∑ x ∈ s, factors c x) : ℂ) =
      ∑ j, u j * ∑ x, ψ j x * (factors c x : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,← he,ite_mul,one_mul,zero_mul,← sum_filter]
    simp
  rw [← Real.norm_eq_abs,← Complex.norm_real,hh]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hu (by positivity)))
  rw [sum_mul]
  exact sum_le_sum fun j _ => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ (show (0:ℝ) < t by exact_mod_cast (show 0 < t by nlinarith))).mpr
      (estimate hc hj ht hp (ψ j))) (norm_nonneg _))

theorem restricted_residue [Nonempty J] (ht : 1024 ≤ t^2) (hp : (t^2)^2 ≤ p)
    (hj : Fintype.card J ≤ 16) {s : Finset (ZMod p)} {L : ℝ}
    (hs : Expansion s L) {c : J → ZMod p} (hc : Function.Injective c) :
    |∑ x ∈ s, signedFactors c x| ≤
      L*(64*p/t)+Fintype.card J := by
  let t := univ.image fun j => -c j
  have he : |(∑ x ∈ s, signedFactors c x) - ∑ x ∈ s, factors c x| ≤ (Fintype.card J:ℝ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => zero_cost c x).trans ?_)
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show (s.filter fun x => x ∈ t).card ≤ Fintype.card J from
      (card_le_card fun _ h => (mem_filter.mp h).2).trans (card_image_le.trans card_univ.le))
  have hb := restricted_sum ht hp hj hs hc
  rw [abs_le] at he hb ⊢
  constructor <;> linarith

end CharacterSum

end Arithmetic
