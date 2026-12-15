module

public import SmallRate

/-! Absorb the polynomial factors as the ratio of length to memory tends to infinity. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

open Filter

theorem poly {η : ℝ} (he : 0 < η) :
    ∃ U : ℝ, ∀ u ≥ U, (2:ℝ)^113*u^80 ≤ (2:ℝ)^(η*u) := by
  let d := Real.log 2 * η
  have pd : 0 < d := mul_pos (Real.log_pos (by norm_num)) he
  obtain ⟨A,h⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop 80).eventually (eventually_ge_atTop ((2:ℝ)^113/d^80)))
  refine ⟨max 1 (A/d),?_⟩
  intro u hu
  obtain ⟨pu,au⟩ := max_le_iff.mp hu
  have up : 0 < u := by linarith
  have e := h (d*u) (by rw [mul_comm]; exact (div_le_iff₀ pd).mp au)
  change (2:ℝ)^113/d^80 ≤ Real.exp (d*u)/(d*u)^80 at e
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow,mul_left_comm] at e
  rw [Real.rpow_def_of_pos (by norm_num),← mul_assoc]
  exact le_of_mul_le_mul_left (e.trans_eq (mul_comm _ _)) (by positivity : 0 < d^80)

def passes (α x : ℝ) := ⌈α*Real.logb 2 x⌉₊

theorem growth (M : ℕ) {α η : ℝ} (pa : 0 < α) (ha : α < 1/9) (he : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x ≥ R, M ≤ passes α x ∧
      (↑(divisor (passes α x)*(passes α x)^8) : ℝ) ≤ x^(9*α+η) := by
  obtain ⟨U,hu⟩ := poly he
  obtain ⟨A,h⟩ := eventually_atTop.mp
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (max U (max 2 (M/α)))))
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  intro x hx
  obtain ⟨x1,xa⟩ := max_le_iff.mp hx
  let u := Real.logb 2 x
  let k := passes α x
  obtain ⟨u1,u2⟩ := max_le_iff.mp (h x xa)
  obtain ⟨u3,u4⟩ := max_le_iff.mp u2
  have up : 2 ≤ u := u3
  have lo : α*u ≤ k := Nat.le_ceil _
  have hi : (k:ℝ) < α*u+1 := Nat.ceil_lt_add_one (mul_nonneg pa.le (show 0 ≤ u by linarith))
  have ku : (k:ℝ) ≤ u := by nlinarith
  have mk : (M:ℝ) ≤ k := le_trans ((div_le_iff₀ pa).mp u4) (by rw [mul_comm]; exact lo)
  refine ⟨by exact_mod_cast mk,?_⟩
  change (↑(divisor k*k^8) : ℝ) ≤ _
  have xp : 0 < x := by linarith
  have e : x^(9*α+η) = (2:ℝ)^(9*α*u) * (2:ℝ)^(η*u) := by
    rw [← Real.rpow_add (by norm_num),show 9*α*u+η*u = u*(9*α+η) by ring,
      Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) xp]
  rw [e,divisor]
  push_cast
  rw [mul_assoc,← pow_add]
  have z : (2:ℝ)^(9*k+104) ≤ (2:ℝ)^(9*α*u) * 2^113 := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast _ 113,← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  refine (mul_le_mul z (pow_le_pow_left₀ (by positivity) ku 80) (by positivity) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu u u1) (by positivity)

end ProbeBounds.Time.Small
