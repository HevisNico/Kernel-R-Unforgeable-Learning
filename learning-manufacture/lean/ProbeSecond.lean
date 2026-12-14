module

public import ProbeCancellation

/-! The second tree estimate. The diagonal costs exactly one inverse
completion count times the probability of retaining a list of marks. -/
@[expose] public section
noncomputable section
namespace ProbeBounds
open scoped BigOperators ComplexConjugate Classical

variable {Z : Type} [Fintype Z] [Nonempty Z] {r c : ℝ}

theorem diagonal_sum (K : Z → Z → ℂ)
    (diag : ∀ z, ‖K z z‖ ≤ r) (off : ∀ z w, z ≠ w → ‖K z w‖ ≤ c) (hc : 0 ≤ c) :
    ‖𝔼 z, 𝔼 w, K z w‖ ≤ (Fintype.card Z : ℝ)⁻¹ * r + c := by
  refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro z _
  have g : (𝔼 w, if z = w then r else 0) = (Fintype.card Z : ℝ)⁻¹ * r := by
    simp [Finset.expect_eq_sum_div_card,div_eq_inv_mul]
  refine (norm_avg _).trans ?_
  rw [← g,← Fintype.expect_const (ι := Z) c,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun w _ => ?_
  by_cases h : z = w
  · subst w; simpa using (diag z).trans (le_add_of_nonneg_right hc)
  simpa [h] using off z w h

variable {I A : Type} [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A]
  {U : Finset I} {d a : ℕ} {β : ℝ}

namespace Profile
variable (P : Profile U A Z d r) (f : (I → A) → Z → ℂ)

omit [Fintype Z] [Nonempty Z] in
theorem diagonal (unit : ∀ x z, ‖f x z‖ ≤ 1) (hr : 0 ≤ r) (z : Z) :
    ‖𝔼 x, kernel U d (P.H x) (P.term f x) z z‖ ≤ r := by
  refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  by_cases e : P.B x z = 0
  · simpa [kernel,term,e] using hr
  simp only [kernel,Finset.inter_self,P.mass x z e,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hr,RCLike.norm_conj]
  have u := P.term_le f unit x z
  exact mul_le_of_le_one_right hr ((mul_le_of_le_one_left (norm_nonneg _) u).trans u)

theorem second (unit : ∀ x z, ‖f x z‖ ≤ 1) (hr : 0 < r)
    (hu : U.Nonempty) (hb : 0 ≤ β) (bias : Bias U a β f) :
    (𝔼 x, ‖𝔼 z, P.term f x z‖^2) ≤ (r^2)⁻¹ *
      ((Fintype.card Z : ℝ)⁻¹ * r + (((a:ℝ)/U.card)^d + β)) := by
  let E := fun x => energy U d (P.H x) (P.term f x)
  have lower : r^2 * (𝔼 x, ‖𝔼 z, P.term f x z‖^2) ≤ 𝔼 x, E x := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => energy_lower _ _ (P.sub x) hu ?_
    intro z h
    exact P.mass x z (fun e => h (by simp [term,e]))
  have pos : 0 ≤ 𝔼 x, E x :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
  have expand : (↑(𝔼 x, E x) : ℂ) =
      𝔼 z, 𝔼 w, 𝔼 x, kernel U d (P.H x) (P.term f x) z w := by
    rw [cast_avg]
    simp_rw [E,expand_energy _ _ (P.sub _)]
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
  rw [le_inv_mul_iff₀ (by positivity)]
  refine lower.trans ?_
  rw [← abs_of_nonneg pos,← Real.norm_eq_abs,← Complex.norm_real,expand]
  exact diagonal_sum _ (P.diagonal f unit hr.le)
    (P.off_diagonal f unit hb bias) (by positivity)

end Profile
end ProbeBounds
