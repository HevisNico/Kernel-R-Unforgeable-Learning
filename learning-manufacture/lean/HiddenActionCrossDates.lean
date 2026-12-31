import HiddenActionCross
import HiddenActionBounds

/-!
# First dates of the two command outputs

Endpoint comparisons from page 6 apply to the actual arrival times. For
the early test use the earliest permitted arrivals. For the late test use
the latest permitted arrivals. Both pulses are within their rising branch
at either endpoint.
-/

noncomputable section

namespace HiddenAction

open Real

private theorem delayed_first {u v lo hi : ℝ} {i j : ℕ}
    (hu : 0.21968 < u ∧ u < 0.21970) (hv : 0.65317 < v ∧ v < 0.65319)
    (hl : 1.66 ≤ lo) (hlu : lo < hi) (hr : hi ≤ 2)
    (bounds :
      gain i * h (lo-1-0.21968) + gain j * h (lo-1-0.65317) < 0.9 ∧
      0.9 < gain i * h (hi-1-0.21970) + gain j * h (hi-1-0.65319)) :
    First (charge 0 (gain i) (gain j) (1+u) (1+v))
        (date (charge 0 (gain i) (gain j) (1+u) (1+v))) ∧
      lo < date (charge 0 (gain i) (gain j) (1+u) (1+v)) ∧
      date (charge 0 (gain i) (gain j) (1+u) (1+v)) < hi := by
  have gi : 0 ≤ gain i := mul_nonneg (by norm_num) (exp_nonneg _)
  have gj : 0 ≤ gain j := mul_nonneg (by norm_num) (exp_nonneg _)
  refine charge_first le_rfl gi gj (by linarith) hlu
    (by linarith [hu.2]) (by linarith [hv.2]) (by linarith [hu.1]) (by linarith [hv.1]) ?_ ?_
  · rw [zero_add]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left ?_ gi)
      (mul_le_mul_of_nonneg_left ?_ gj)) bounds.1
    · exact h_strictMono.monotoneOn ⟨by linarith [hu.2],by linarith [hu.1]⟩
        ⟨by linarith,by linarith⟩ (by linarith [hu.1])
    · exact h_strictMono.monotoneOn ⟨by linarith [hv.2],by linarith [hv.1]⟩
        ⟨by linarith,by linarith⟩ (by linarith [hv.1])
  refine bounds.2.trans_le (add_le_add (mul_le_mul_of_nonneg_left ?_ gi)
    (mul_le_mul_of_nonneg_left ?_ gj))
  · exact h_strictMono.monotoneOn ⟨by linarith,by linarith⟩
      ⟨by linarith [hu.2],by linarith [hu.1]⟩ (by linarith [hu.2])
  · exact h_strictMono.monotoneOn ⟨by linarith,by linarith⟩
      ⟨by linarith [hv.2],by linarith [hv.1]⟩ (by linarith [hv.2])

/-- The earlier pulse has the gain of three doses. -/
theorem strong_first {u v : ℝ}
    (hu : 0.21968 < u ∧ u < 0.21970) (hv : 0.65317 < v ∧ v < 0.65319) :
    First (charge 0 (gain 3) (gain 2) (1+u) (1+v))
        (date (charge 0 (gain 3) (gain 2) (1+u) (1+v))) ∧
      1.7304 < date (charge 0 (gain 3) (gain 2) (1+u) (1+v)) ∧
      date (charge 0 (gain 3) (gain 2) (1+u) (1+v)) < 1.7306 :=
  delayed_first hu hv (by norm_num) (by norm_num) (by norm_num) strong_bounds

/-- The earlier pulse has the gain of two doses. -/
theorem weak_first {u v : ℝ}
    (hu : 0.21968 < u ∧ u < 0.21970) (hv : 0.65317 < v ∧ v < 0.65319) :
    First (charge 0 (gain 2) (gain 3) (1+u) (1+v))
        (date (charge 0 (gain 2) (gain 3) (1+u) (1+v))) ∧
      1.8507 < date (charge 0 (gain 2) (gain 3) (1+u) (1+v)) ∧
      date (charge 0 (gain 2) (gain 3) (1+u) (1+v)) < 1.8509 :=
  delayed_first hu hv (by norm_num) (by norm_num) (by norm_num) weak_bounds

end HiddenAction
