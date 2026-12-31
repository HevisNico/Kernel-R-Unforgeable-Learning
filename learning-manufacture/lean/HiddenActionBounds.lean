import HiddenActionBoundsPulse

/-!
# Threshold certificates for the six nominal cells

*When can a hidden past still choose an action?*, Theorem 1, pp. 5–6.
Synchronous left endpoints allow an initial excess of up to a millionth.
The staggered command is applied after reopening at exact rest. For the
upper bound on the response at a left endpoint use both earliest arrivals,
and for the lower bound on the right use both latest arrivals.
-/

namespace HiddenAction

open Bounds

theorem single_bounds :
    0.000001 + gain 3 * h 0.65317 < 0.9 ∧ 0.9 < gain 3 * h 0.65319 := by
  constructor
  · refine lt_of_le_of_lt (add_le_add le_rfl (term_hi ?_ ?_ ?_)) ?_
    all_goals norm_num [pulseHi, upper, lower, series]
  · refine lt_of_lt_of_le ?_ (term_lo ?_ ?_ ?_)
    all_goals norm_num [pulseLo, upper, lower, series]

theorem double_bounds :
    0.000001 + (gain 3 + gain 3) * h 0.21968 < 0.9 ∧ 0.9 < (gain 3 + gain 3) * h 0.21970 := by
  rw [add_mul, add_mul]
  constructor
  · refine lt_of_le_of_lt (add_le_add le_rfl (add_le_add (term_hi ?_ ?_ ?_) (term_hi ?_ ?_ ?_))) ?_
    all_goals norm_num [pulseHi, upper, lower, series]
  · refine lt_of_lt_of_le ?_ (add_le_add (term_lo ?_ ?_ ?_) (term_lo ?_ ?_ ?_))
    all_goals norm_num [pulseLo, upper, lower, series]

theorem mixed_bounds :
    0.000001 + (gain 3 + gain 0) * h 0.475 < 0.9 ∧ 0.9 < (gain 3 + gain 0) * h 0.482 := by
  rw [add_mul, add_mul]
  constructor
  · refine lt_of_le_of_lt (add_le_add le_rfl (add_le_add (term_hi ?_ ?_ ?_) (term_hi ?_ ?_ ?_))) ?_
    all_goals norm_num [pulseHi, upper, lower, series]
  · refine lt_of_lt_of_le ?_ (add_le_add (term_lo ?_ ?_ ?_) (term_lo ?_ ?_ ?_))
    all_goals norm_num [pulseLo, upper, lower, series]

theorem joint_bounds :
    0.000001 + (gain 2 + gain 3) * h 0.306 < 0.9 ∧ 0.9 < (gain 2 + gain 3) * h 0.310 := by
  rw [add_mul, add_mul]
  constructor
  · refine lt_of_le_of_lt (add_le_add le_rfl (add_le_add (term_hi ?_ ?_ ?_) (term_hi ?_ ?_ ?_))) ?_
    all_goals norm_num [pulseHi, upper, lower, series]
  · refine lt_of_lt_of_le ?_ (add_le_add (term_lo ?_ ?_ ?_) (term_lo ?_ ?_ ?_))
    all_goals norm_num [pulseLo, upper, lower, series]

theorem strong_bounds :
    gain 3 * h (1.7304-1-0.21968) + gain 2 * h (1.7304-1-0.65317) < 0.9 ∧
    0.9 < gain 3 * h (1.7306-1-0.21970) + gain 2 * h (1.7306-1-0.65319) := by
  constructor
  · refine lt_of_le_of_lt (add_le_add (term_hi ?_ ?_ ?_) (term_hi ?_ ?_ ?_)) ?_
    all_goals norm_num [pulseHi, upper, lower, series]
  · refine lt_of_lt_of_le ?_ (add_le_add (term_lo ?_ ?_ ?_) (term_lo ?_ ?_ ?_))
    all_goals norm_num [pulseLo, upper, lower, series]

theorem weak_bounds :
    gain 2 * h (1.8507-1-0.21968) + gain 3 * h (1.8507-1-0.65317) < 0.9 ∧
    0.9 < gain 2 * h (1.8509-1-0.21970) + gain 3 * h (1.8509-1-0.65319) := by
  constructor
  · refine lt_of_le_of_lt (add_le_add (term_hi ?_ ?_ ?_) (term_hi ?_ ?_ ?_)) ?_
    all_goals norm_num [pulseHi, upper, lower, series]
  · refine lt_of_lt_of_le ?_ (add_le_add (term_lo ?_ ?_ ?_) (term_lo ?_ ?_ ?_))
    all_goals norm_num [pulseLo, upper, lower, series]

theorem silent_bound : 0.000001 + (gain 2 + gain 1) * h 1 < 0.9 := by
  rw [add_mul]
  refine lt_of_le_of_lt (add_le_add le_rfl (add_le_add (term_hi ?_ ?_ ?_) (term_hi ?_ ?_ ?_))) ?_
  all_goals norm_num [pulseHi, upper, lower, series]

theorem gain_lt_four : gain 3 < 4 := by
  refine lt_of_le_of_lt (gain_hi ?_ le_rfl) ?_
  all_goals norm_num [upper, series]

theorem sensor_bound : 0.975 < 36 * h 0.02 := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (enclose ?_ ?_).1 ?_)
  all_goals norm_num [pulseLo, upper, lower, series]

end HiddenAction
