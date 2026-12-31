import HiddenActionCross
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The continuous READY equation

The explicit charge used in *When can a hidden past still choose an action?*
is the unique continuous solution during admission with fixed input gains.
The pulse is present on a half-open interval. Using right derivatives covers
both endpoints of that interval, even for simultaneous events. As elsewhere
the charge variable denotes excess over rest.
-/

noncomputable section

namespace HiddenAction

open Real Set Filter Topology

/-- Raw input current, with the original age retained at expiry. -/
def current (u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u < 1 then alpha * exp (-alpha * u) else 0

private theorem h_ready (u : ℝ) :
    HasDerivAt h (alpha * exp (-alpha * u) - h u / 2) u := by
  have ha : alpha - 1/2 ≠ 0 := by
    unfold alpha
    rw [show (4 : ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9]
  convert h_deriv u using 1
  unfold h
  have hk := congrArg (fun x => x * exp (-alpha * u)) (div_mul_cancel₀ alpha ha)
  linarith only [hk]

theorem pulse_zero {u : ℝ} (hu : u ≤ 0) : pulse u = 0 := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [pulse,h_zero]
  exact ite_eq_left hu

/-- The response is continuous at arrival and expiry by `continuous_pulse`.
Its right derivative changes at precisely these points. -/
theorem pulse_ready (u : ℝ) :
    HasDerivWithinAt pulse (current u - pulse u / 2) (Ici u) u := by
  rcases lt_or_ge u 0 with hu | hu
  · rw [pulse_zero hu.le, current, ite_eq_right (not_and.mpr (fun h => False.elim (hu.not_ge h))),
      zero_div,sub_zero]
    apply (hasDerivAt_const u (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with x hx
    exact pulse_zero (le_of_lt hx)
  rcases lt_or_ge u 1 with hu' | hu'
  · rw [pulse_eq hu hu'.le, current, ite_eq_left ⟨hu,hu'⟩]
    apply (h_ready u).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu')] with x hx hx'
    exact pulse_eq (hu.trans hx) (le_of_lt hx')
  rw [current, ite_eq_right (fun h => hu'.not_gt h.2), pulse_tail hu']
  have hd := ((((hasDerivAt_id' u).sub_const 1).neg.div_const (2 : ℝ)).exp.const_mul (h 1))
  have he : 0 - h 1 * exp (-(u-1)/2) / 2 = h 1 * (exp (-(u-1)/2) * (-1/2)) := by ring
  rw [he]
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact pulse_tail (hu'.trans hx)

private theorem shifted_pulse (s u : ℝ) :
    HasDerivWithinAt (fun t => pulse (t-s)) (current (u-s) - pulse (u-s)/2) (Ici u) u := by
  have hs : MapsTo (fun t => t-s) (Ici u) (Ici (u-s)) :=
    fun x h => sub_le_sub (show u ≤ x from h) (le_refl s)
  have hd := (pulse_ready (u-s)).comp u
    ((hasDerivAt_id' u).sub_const s).hasDerivWithinAt hs
  rw [mul_one] at hd
  exact hd

theorem charge_initial (x a b : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    charge x a b s t 0 = x := by
  simp [charge,pulse_zero (neg_nonpos.mpr hs),pulse_zero (neg_nonpos.mpr ht)]

/-- Main READY law for the two outer ports with the middle port idle. -/
theorem charge_ready (x a b s t u : ℝ) :
    HasDerivWithinAt (charge x a b s t)
      (a * current (u-s) + b * current (u-t) - charge x a b s t u / 2) (Ici u) u := by
  have hr := ((hasDerivAt_id' u).neg.div_const (2 : ℝ)).exp.const_mul x
  have hd := (hr.hasDerivWithinAt.add ((shifted_pulse s u).const_mul a)).add
    ((shifted_pulse t u).const_mul b)
  convert hd using 1
  · rfl
  simp only [charge,Pi.neg_apply]
  ring

/-- Uniqueness up to any time horizon on which the main cell is admitting
both inputs at their fixed gains. Multiply the difference of the two
solutions by the inverse of the leak and compare with the zero function. -/
theorem charge_unique {q : ℝ → ℝ} {x a b s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hc : ContinuousOn q (Icc 0 T)) (h0 : q 0 = x)
    (hd : ∀ u ∈ Ico 0 T, HasDerivWithinAt q
      (a * current (u-s) + b * current (u-t) - q u / 2) (Ici u) u) :
    EqOn q (charge x a b s t) (Icc 0 T) := by
  let z := fun u => (q u - charge x a b s t u) * exp (u/2)
  have zc : ContinuousOn z (Icc 0 T) :=
    (hc.sub (continuous_charge x a b s t).continuousOn).mul (by fun_prop)
  have z0 : z 0 = 0 := by simp [z, h0, charge_initial x a b hs ht]
  have zd : ∀ u ∈ Ico 0 T, HasDerivWithinAt z 0 (Ici u) u := by
    intro u hu
    have d := ((hd u hu).sub (charge_ready x a b s t u)).mul
      ((hasDerivAt_id' u).div_const (2 : ℝ)).exp.hasDerivWithinAt
    convert d using 1
    simp only [Pi.sub_apply]
    ring
  intro u hu
  have zu := (constant_of_has_deriv_right_zero zc zd u hu).trans z0
  exact sub_eq_zero.mp ((mul_eq_zero.mp zu).resolve_right (exp_pos (u/2)).ne')

/-- Before expiry an input's current is large compared to the charge it
has already contributed. This leaves room for the leak of a small residual. -/
private theorem before_expiry {u a : ℝ} (ha : 0 ≤ a) (hu : a = 0 ∨ u < 1) :
    a * pulse u ≤ 1.9 * (a * current u) := by
  rcases hu with rfl | hu
  · simp
  rcases lt_or_ge u 0 with hneg | hpos
  · simp [pulse_zero hneg.le, current, hneg.not_ge]
  have hα : 1.38 < alpha := by
    unfold alpha
    rw [show (4 : ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9]
  have hw : 0 < alpha - 1/2 := by linarith
  have he : exp ((alpha - 1/2) * u) ≤ 8/3 := by
    refine (exp_le_exp.mpr (mul_le_of_le_one_right hw.le hu.le)).trans ?_
    rw [exp_sub, show exp alpha = 4 from exp_log (by norm_num)]
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith [add_one_le_exp (1/2)]
  have he' : (exp ((alpha - 1/2) * u) - 1) / (alpha - 1/2) ≤ 1.9 :=
    (div_le_iff₀ hw).mpr (by linarith)
  have hc : 0 ≤ current u := by
    rw [current, ite_eq_left ⟨hpos, hu⟩]
    exact mul_nonneg (by linarith) (exp_nonneg _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he' (mul_nonneg ha hc))
  rw [current, ite_eq_left ⟨hpos,hu⟩,pulse_eq hpos hu.le,h,
    show -u/2 = (alpha - 1/2)*u + -alpha*u by ring, exp_add]
  ring

/-- Each first contact in the allowed pulse-age window is an upward
crossing. Here the right side is the continuation in READY used to
decide the event, before switching to FAST. -/
theorem First.upward {x a b s t r : ℝ} (hf : First (charge x a b s t) r)
    (hx : 0 ≤ x) (hx' : x ≤ 0.000001) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a = 0 ∨ r-s < 1) (ht : b = 0 ∨ r-t < 1) :
    ∀ᶠ u in 𝓝[>] r, 0.9 < charge x a b s t u := by
  have hres := mul_le_of_le_one_right hx
    (exp_le_one_iff.mpr (show -r/2 ≤ 0 by linarith [hf.1]))
  have hpos : 0 < a * current (r-s) + b * current (r-t) - charge x a b s t r / 2 := by
    have hq := hf.2.1
    unfold charge at hq ⊢
    linarith only [before_expiry ha hs, before_expiry hb ht, hx', hres, hq]
  have hd := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl r)).mp
    (charge_ready x a b s t r).Ioi_of_Ici
  filter_upwards [hd.eventually (eventually_gt_nhds hpos), self_mem_nhdsWithin] with u hu hur
  rw [← hf.2.1]
  exact (slope_pos_iff_of_le (le_of_lt hur)).mp hu

end HiddenAction
