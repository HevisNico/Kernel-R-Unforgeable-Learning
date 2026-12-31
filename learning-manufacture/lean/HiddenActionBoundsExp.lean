import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational enclosures for nominal pulses

We divide the argument by four before using the degree-nine exponential
series. On the smaller interval the remainder is below one billionth.
The two resulting rational polynomials are evaluated at rational arguments
only after proving the analytic error bound for all real arguments.
-/

namespace HiddenAction

open Real

noncomputable section

namespace Bounds

def series (x : ℝ) : ℝ :=
  1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 + x^8/40320 + x^9/362880

theorem series_error {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |exp x - series x| ≤ 1 / 1000000000 := by
  have b := Real.exp_bound (hx.trans (by norm_num)) (n := 10) (by decide)
  have he : (∑ i ∈ Finset.range 10, x ^ i / (i.factorial : ℝ)) = series x := by
    norm_num [Finset.sum_range_succ, Nat.factorial, series]
  rw [he] at b
  apply b.trans
  have p := pow_le_pow_left₀ (abs_nonneg x) hx 10
  norm_num [Nat.factorial] at p ⊢
  linarith

def lower (x : ℝ) : ℝ := (series (x / 4) - 1 / 1000000000) ^ 4
def upper (x : ℝ) : ℝ := (series (x / 4) + 1 / 1000000000) ^ 4

theorem exp_bounds {x : ℝ} (hx : |x| ≤ 2) :
    lower x ≤ exp x ∧ exp x ≤ upper x := by
  have hy : |x / 4| ≤ 1 / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  obtain ⟨hl, hr⟩ := abs_le.mp (series_error hy)
  have e : exp x = exp (x / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num; ring
  have hp := Real.add_one_le_exp (x / 4)
  have hy' := (abs_le.mp hy).1
  rw [e]
  exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) 4,
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4⟩

end Bounds

end

end HiddenAction
