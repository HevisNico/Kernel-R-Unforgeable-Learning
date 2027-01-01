import HiddenActionBounds
import HiddenActionCross

/-!
# Carrying excess charge across silent slots

For the small gain sums in the training table, the two pulses together
cannot reach threshold, even if they arrive at different times. Both
pulses end no later than time three. Their contributions then decay
enough to re-establish the starting bound for the next slot.

The last result treats the two single-pulse upstream spikes at the end
of training. Their arrival times need not be identical.
-/

namespace HiddenAction

open Real

private theorem decay_tail {x : ℝ} (hx : x ≤ -14) : exp x ≤ 0.000001 := by
  calc
    exp x ≤ exp (↑(14 : ℕ) * (-1)) := exp_le_exp.mpr (by norm_num; exact hx)
    _ = exp (-1) ^ 14 := Real.exp_nat_mul _ _
    _ ≤ (0.368 : ℝ) ^ 14 :=
      pow_le_pow_left₀ (exp_nonneg _) (exp_neg_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ 0.000001 := by norm_num

theorem residual {x a b s t : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 0.000001) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ≤ 2) (ht : t ≤ 2) (hab : a + b ≤ gain 2 + gain 1) :
    (∀ u, 0 ≤ u → charge x a b s t u < 0.9) ∧
      0 ≤ charge x a b s t 32 ∧ charge x a b s t 32 ≤ 0.000001 := by
  have hp := h_nonneg zero_le_one (le_refl 1)
  have total : x + a * h 1 + b * h 1 < 0.9 := by
    rw [add_assoc, ← add_mul]
    exact (add_le_add hx' (mul_le_mul_of_nonneg_right hab hp)).trans_lt silent_bound
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have hr := mul_le_of_le_one_right hx (exp_le_one_iff.mpr (show -u/2 ≤ 0 by linarith))
    exact (add_le_add (add_le_add hr (mul_le_mul_of_nonneg_left (pulse_le (u-s)) ha))
      (mul_le_mul_of_nonneg_left (pulse_le (u-t)) hb)).trans_lt total
  · exact add_nonneg (add_nonneg (mul_nonneg hx (exp_nonneg _))
      (mul_nonneg ha (pulse_nonneg _))) (mul_nonneg hb (pulse_nonneg _))
  have small {r : ℝ} (hr : r ≤ 2) : pulse (32-r) ≤ h 1 * 0.000001 := by
    rw [pulse_tail (by linarith : 1 ≤ 32-r)]
    exact mul_le_mul_of_nonneg_left (decay_tail (by linarith)) hp
  calc
    charge x a b s t 32 ≤ x * 0.000001 + a * (h 1 * 0.000001) + b * (h 1 * 0.000001) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (decay_tail (by norm_num)) hx)
        (mul_le_mul_of_nonneg_left (small hs) ha)) (mul_le_mul_of_nonneg_left (small ht) hb)
    _ = (x + a * h 1 + b * h 1) * 0.000001 := by ring
    _ ≤ 0.000001 := by linarith only [total]

theorem joint_first {x a b s t : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 0.000001) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = gain 2 + gain 3)
    (hs : 1.65317 < s ∧ s < 1.65319) (ht : 1.65317 < t ∧ t < 1.65319) :
    ∃ f, First (charge x a b s t) f ∧ 1.95917 < f ∧ f < 1.96319 := by
  refine ⟨_, charge_first hx ha hb (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_⟩
  · have early {r : ℝ} (hr : 1.65317 < r ∧ r < 1.65319) : h (1.95917-r) ≤ h 0.306 :=
      h_strictMono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
    refine (add_le_add (add_le_add hx' (mul_le_mul_of_nonneg_left (early hs) ha))
      (mul_le_mul_of_nonneg_left (early ht) hb)).trans_lt ?_
    rw [add_assoc, ← add_mul, hab]
    exact joint_bounds.1
  · have late {r : ℝ} (hr : 1.65317 < r ∧ r < 1.65319) : h 0.310 ≤ h (1.96319-r) :=
      h_strictMono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    refine lt_of_lt_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_left (late hs) ha)
      (mul_le_mul_of_nonneg_left (late ht) hb))
    rw [← add_mul, hab]
    exact joint_bounds.2

end HiddenAction
