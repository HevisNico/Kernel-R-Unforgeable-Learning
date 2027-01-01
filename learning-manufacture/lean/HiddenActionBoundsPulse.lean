import Mathlib.Tactic.Positivity
import HiddenActionDefs
import HiddenActionBoundsExp

/-!
# Rational upper and lower bounds on the pulse profile

The prefactor decreases with the logarithm, while the difference of the
two exponentials increases with it. We enclose them separately.
-/

noncomputable section

namespace HiddenAction.Bounds

open Real

theorem alpha_enclosure : 1.38629436 < alpha ∧ alpha < 1.38629437 := by
  rw [alpha, log_four_eq]
  constructor
  · linarith only [log_two_gt_d9]
  · linarith only [log_two_lt_d9]

theorem factor_enclosure :
    1.56414665 ≤ alpha / (alpha - 1/2) ∧ alpha / (alpha - 1/2) ≤ 1.56414666 := by
  obtain ⟨hl, hr⟩ := alpha_enclosure
  have hp : 0 < alpha - 1/2 := by linarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

def pulseLo (x : ℝ) : ℝ := 1.56414665 * (lower (-x/2) - upper (-1.38629436 * x))
def pulseHi (x : ℝ) : ℝ := 1.56414666 * (upper (-x/2) - lower (-1.38629437 * x))

theorem enclose {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    pulseLo x ≤ h x ∧ h x ≤ pulseHi x := by
  have a := alpha_enclosure
  have b := factor_enclosure
  have hp : 0 ≤ exp (-x/2) - exp (-alpha * x) :=
    sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith only [a.1, hx]))
  have q := exp_bounds (x := -x/2) (by rw [abs_le]; constructor <;> linarith)
  have l := exp_bounds (x := -1.38629437 * x) (by rw [abs_le]; constructor <;> linarith)
  have u := exp_bounds (x := -1.38629436 * x) (by rw [abs_le]; constructor <;> linarith)
  have mi : lower (-1.38629437 * x) ≤ exp (-alpha * x) :=
    l.1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg a.2.le) hx))
  have ma : exp (-alpha * x) ≤ upper (-1.38629436 * x) :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg a.1.le) hx)).trans u.2
  exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub q.1 ma) (by norm_num : (0:ℝ) ≤ 1.56414665)).trans
            (mul_le_mul_of_nonneg_right b.1 hp),
    (mul_le_mul_of_nonneg_right b.2 hp).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub q.2 mi) (by norm_num))⟩

theorem pulse_hi {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : pulseHi x ≤ y) :
    h x ≤ y := (enclose hx hx').2.trans hm

theorem pulse_lo {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : y ≤ pulseLo x) :
    y ≤ h x := hm.trans (enclose hx hx').1

theorem gain_hi {n : ℕ} {y : ℝ} (ho : |(0.6:ℝ) * n| ≤ 2)
    (hu : 0.3 * upper (0.6 * n) ≤ y) : gain n ≤ y :=
  (mul_le_mul_of_nonneg_left (exp_bounds ho).2 (by norm_num : (0:ℝ) ≤ 0.3)).trans hu

theorem gain_lo {n : ℕ} {y : ℝ} (ho : |(0.6:ℝ) * n| ≤ 2)
    (hu : y ≤ 0.3 * lower (0.6 * n)) : y ≤ gain n :=
  hu.trans (mul_le_mul_of_nonneg_left (exp_bounds ho).1 (by norm_num))

end HiddenAction.Bounds

namespace HiddenAction.Bounds

open Real

theorem h_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ h x := by
  apply mul_nonneg (le_trans (by norm_num) factor_enclosure.1)
  exact sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith only [alpha_enclosure.1, hx]))

theorem term_hi {n : ℕ} {x : ℝ} (hn : |(0.6:ℝ) * n| ≤ 2) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    gain n * h x ≤ 0.3 * upper (0.6 * n) * pulseHi x :=
  mul_le_mul (gain_hi hn le_rfl) (enclose hx hx').2 (h_nn hx)
    (mul_nonneg (by norm_num) (by unfold upper; positivity))

theorem term_lo {n : ℕ} {x : ℝ} (hn : |(0.6:ℝ) * n| ≤ 2) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0.3 * lower (0.6 * n) * pulseLo x ≤ gain n * h x :=
  (mul_le_mul_of_nonneg_left (enclose hx hx').1
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.3) (by unfold lower; positivity : 0 ≤ lower (0.6 * n)))).trans
      (mul_le_mul_of_nonneg_right (gain_lo hn le_rfl) (h_nn hx))

end HiddenAction.Bounds
