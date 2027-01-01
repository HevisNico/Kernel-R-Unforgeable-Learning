import HiddenActionRecoveryEnergy
import HiddenActionCrossODE
import Mathlib.Tactic.FieldSimp

/-!
# Sensor and recovery dates from the nominal cell equations

*When can a hidden past still choose an action?*, pages 3 and 6.
The timestamps in the cumulative drains follow from the three auxiliary
thresholds and their exponential decay rates. FAST and SLOW use the same
argument. Each duration is a first hitting time.
-/

noncomputable section

namespace HiddenAction.Recovery

open Real Set Filter Topology

/-- Auxiliary charge during READY as a function of pulse age. -/
def sensing (u : ℝ) : ℝ := 0.025 + sensor * pulse u

theorem sensor_first :
    sensing 0 = 0.025 ∧ sensing 0.02 = 1 ∧
    ∀ u ∈ Ico 0 0.02, sensing u < 1 := by
  have hh : 0 < h 0.02 := by linarith [sensor_bound]
  have h₁ : sensing 0.02 = 1 := by
    unfold sensing sensor
    rw [pulse_eq (by norm_num) (by norm_num), div_mul_cancel₀ _ hh.ne']
    norm_num
  refine ⟨?_, h₁, ?_⟩
  · simp [sensing, pulse, h_zero]
  intro u hu
  rw [← h₁]
  unfold sensing
  have hu' : u ≤ 1 := by linarith [hu.2]
  rw [pulse_eq hu.1 hu', pulse_eq (by norm_num) (by norm_num)]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (h_strictMono ⟨hu.1, hu'⟩ ⟨by norm_num, by norm_num⟩ hu.2) sensor_bounds.1) _

/-- Exact state at age t in a constant-rate drain. -/
def draining (x rate t : ℝ) : ℝ := x * exp (-rate * t)

theorem draining_ode (x r t : ℝ) :
    HasDerivAt (draining x r) (-r * draining x r t) t := by
  have hd := ((hasDerivAt_id' t).const_mul (-r)).exp.const_mul x
  unfold draining
  convert hd using 1
  ring

/-- A drain starts at x and first reaches y at the end of the given duration. -/
structure Drain (x y rate duration : ℝ) : Prop where
  positive : 0 < duration
  start : draining x rate 0 = x
  hit : draining x rate duration = y
  first : ∀ t ∈ Ico 0 duration, y < draining x rate t

private theorem hit {x y r d : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hd : 0 < d) (he : r * d = log (x / y)) (hy : 0 < y) : Drain x y r d := by
  have h₁ : draining x r d = y := by
    unfold draining
    rw [neg_mul, he, exp_neg, exp_log (div_pos hx hy), inv_div]
    field_simp
  refine ⟨hd, by simp [draining], h₁, ?_⟩
  intro t ht
  rw [← h₁]
  exact mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr (mul_lt_mul_of_neg_left ht.2 (neg_lt_zero.mpr hr))) hx

/-- The MARK and ERROR windows relative to the port arrival. -/
theorem sensor_schedule :
    Drain 1 0.8 markRate (0.04 - 0.02) ∧
    Drain 0.8 0.1 silentRate (1.10 - 0.04) ∧
    Drain 0.1 0.025 errorRate (1.25 - 1.10) := by
  refine ⟨hit (by norm_num) drain_bounds.1 (by norm_num) ?_ (by norm_num),
    hit (by norm_num) drain_bounds.2.2.1 (by norm_num) ?_ (by norm_num),
    hit (by norm_num) drain_bounds.2.2.2.2.1 (by norm_num) ?_ (by norm_num)⟩
  · unfold markRate
    rw [show (0.04 : ℝ) - 0.02 = 0.02 by norm_num,
      div_mul_cancel₀ _ (by norm_num), show (1 : ℝ)/0.8 = 5/4 by norm_num]
  · unfold silentRate
    rw [show (1.10 : ℝ) - 0.04 = 1.06 by norm_num,
      div_mul_cancel₀ _ (by norm_num), show (0.8 : ℝ)/0.1 = 8 by norm_num]
  · unfold errorRate
    rw [show (1.25 : ℝ) - 1.10 = 0.15 by norm_num,
      div_mul_cancel₀ _ (by norm_num), show (0.1 : ℝ)/0.025 = 4 by norm_num]

/-- At the nominal recovery parameter the main unit reaches exactly
its birth charge at age `protection` after firing. -/
theorem main_schedule :
    Drain 1 0.25 alpha 1 ∧ Drain 0.25 0.1 0.08 (protection - 1) := by
  refine ⟨hit (by norm_num) (by unfold alpha; exact log_pos (by norm_num))
      (by norm_num) ?_ (by norm_num), hit (by norm_num) (by norm_num)
      (by linarith [protection_bounds.1]) ?_ (by norm_num)⟩
  · rw [mul_one, alpha, show (1 : ℝ)/0.25 = 4 by norm_num]
  · rw [protection, add_sub_cancel_left, mul_div_cancel₀ _ (by norm_num),
      show (0.25 : ℝ)/0.1 = 5/2 by norm_num]

/-- The sensor sees the current at its actual age, independently of protection. -/
theorem sensor_ode (u : ℝ) :
    HasDerivWithinAt sensing (sensor * current u + (0.025 - sensing u) / 2) (Ici u) u := by
  have hd := ((pulse_ready u).const_mul sensor).const_add 0.025
  convert hd using 1
  · rfl
  unfold sensing
  ring

/-- An arbitrary continuous solution of a fixed-rate drain agrees with the
exponential through every prefix of the drain. -/
theorem draining_unique {q : ℝ → ℝ} {x r T : ℝ}
    (hc : ContinuousOn q (Icc 0 T)) (h₀ : q 0 = x)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (-r * q t) (Ici t) t) :
    EqOn q (draining x r) (Icc 0 T) := by
  let z := fun t => q t * exp (r * t)
  have zc : ContinuousOn z (Icc 0 T) := hc.mul (by fun_prop)
  have z₀ : z 0 = x := by simp [z, h₀]
  have zd : ∀ t ∈ Ico 0 T, HasDerivWithinAt z 0 (Ici t) t := by
    intro t ht
    have d := (hd t ht).mul ((hasDerivAt_id' t).const_mul r).exp.hasDerivWithinAt
    convert d using 1
    ring
  intro t ht
  have zt := (constant_of_has_deriv_right_zero zc zd t ht).trans z₀
  rw [draining, neg_mul, exp_neg, ← div_eq_mul_inv]
  exact (eq_div_iff (exp_pos _).ne').mpr zt

/-- The two endpoints of a cumulative drain agree with the interior formula. -/
theorem Drain.released_eq {x y r a b t : ℝ} (hd : Drain x y r (b-a)) (ht : t ∈ Icc a b) :
    released x y r a b t = x - draining x r (t-a) := by
  unfold released
  split
  · have h : t = a := le_antisymm (by assumption) ht.1
    rw [h, sub_self, hd.start, sub_self]
  split
  · have h : t = b := le_antisymm ht.2 (by assumption)
    rw [h, hd.hit]
  rfl

/-- The derivative of the cumulative dose equals the useful drain current. -/
theorem Drain.useful_current {x y r a b t : ℝ} (hd : Drain x y r (b-a))
    (ht : t ∈ Ioo a b) :
    HasDerivAt (released x y r a b) (r * draining x r (t-a)) t := by
  have d := ((draining_ode x r (t-a)).comp t ((hasDerivAt_id' t).sub_const a)).const_sub x
  rw [mul_one, neg_mul, neg_neg] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact hd.released_eq (Ioo_subset_Icc_self hu)

end HiddenAction.Recovery
