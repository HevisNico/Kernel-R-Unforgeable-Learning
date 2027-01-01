import HiddenActionRecovery
import HiddenActionBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity

/-!
# Power during a nominal slot

*When can a hidden past still choose an action?*, page 6. We evaluate
the work bound of the cell specification. An integrating factor gives
the invariant on each smooth interval. Joining intervals only needs
continuity of energy, even if the work changes abruptly at a switch.
-/

noncomputable section

namespace HiddenAction.Recovery

open Real Set

def sensor : ℝ := 0.975 / h 0.02

theorem sensor_bounds : 0 < sensor ∧ sensor < 36 := by
  have hp : 0 < h 0.02 := by linarith [sensor_bound]
  unfold sensor
  exact ⟨by positivity, (div_lt_iff₀ hp).mpr sensor_bound⟩

theorem drain_bounds :
    0 < markRate ∧ markRate < 12 ∧ 0 < silentRate ∧ silentRate < 2 ∧
    0 < errorRate ∧ errorRate < 10 := by
  have h8 : log 8 = 3 * log 2 := by
    have := Real.log_pow 2 3
    norm_num at this
    exact this
  unfold markRate silentRate errorRate
  rw [Real.log_div (by norm_num) (by norm_num), h8, log_four_eq,
    show (0.02 : ℝ) = 1 / 50 by norm_num, show (1.06 : ℝ) = 53 / 50 by norm_num,
    show (0.15 : ℝ) = 3 / 20 by norm_num]
  simp only [div_div_eq_mul_div]
  exact ⟨by linarith [log_five_gt_d9, log_two_lt_d9],
    by linarith [log_five_lt_d9, log_two_gt_d9], by linarith [log_two_gt_d9],
    by linarith [log_two_lt_d9], by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩

/-- The uniform upper bound for work from the nominal cell specification. -/
def workBound : ℝ :=
  (3 * 4 + 3 * sensor + 1) * alpha + 1.1 + 4.5 * markRate + 2.4 * errorRate

theorem work_lt : workBound < 500 := by
  have ha : 0 < alpha ∧ alpha < 1.5 := by
    rw [alpha, log_four_eq]
    constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]
  have h := mul_le_mul
    (by linarith [sensor_bounds.2] : 3 * 4 + 3 * sensor + 1 ≤ (121 : ℝ))
    ha.2.le ha.1.le (by norm_num)
  unfold workBound
  linarith [drain_bounds.2.1, drain_bounds.2.2.2.2.2]

private theorem weighted_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Ioo a b, 0 ≤ 10 * f t + f' t)
    (ha : 0 ≤ f a) {t : ℝ} (ht : t ∈ Icc a b) : 0 ≤ f t := by
  let G := fun u => exp (10 * u) * f u
  have d : ∀ u ∈ interior (Icc a b),
      HasDerivAt G (exp (10 * u) * (10 * f u + f' u)) u := by
    rw [interior_Icc]
    intro u hu
    have hg := (((hasDerivAt_id' u).const_mul 10).exp).mul (hd u hu)
    convert hg using 1
    ring
  have hm : MonotoneOn G (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact (continuousOn_const.mul (continuousOn_id' _)).rexp.mul hc
    · exact fun u hu => (d u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(d u hu).deriv]
      rw [interior_Icc] at hu
      exact mul_nonneg (exp_pos _).le (h u hu)
  have hh : 0 ≤ G t := (mul_nonneg (exp_pos _).le ha).trans
    (hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)
  exact nonneg_of_mul_nonneg_right hh (exp_pos _)

/-- Throughout one piece of the pump equation, both power inequalities persist. -/
theorem energy_segment {a b : ℝ} {E W : ℝ → ℝ}
    (hc : ContinuousOn E (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt E (10 * (100 - E t) - W t) t)
    (hw : ∀ t ∈ Ioo a b, W t ∈ Icc 0 workBound)
    (he : E a ∈ Icc 50 100) {t : ℝ} (ht : t ∈ Icc a b) : E t ∈ Icc 50 100 := by
  constructor
  · apply sub_nonneg.mp
    exact weighted_nonneg (f := fun u => E u - 50) (hc.sub continuousOn_const)
      (fun u hu => (hd u hu).sub_const 50)
      (fun u hu => by linarith [(hw u hu).2, work_lt]) (sub_nonneg.mpr he.1) ht
  · apply sub_nonneg.mp
    exact weighted_nonneg (f := fun u => 100 - E u) (continuousOn_const.sub hc)
      (fun u hu => (hd u hu).const_sub 100)
      (fun u hu => by linarith [(hw u hu).1]) (sub_nonneg.mpr he.2) ht

/-- Finite concatenations of smooth energy arcs with arbitrary switching dates. -/
inductive Pump (E : ℝ → ℝ) : ℝ → ℝ → Prop
  | arc {a b : ℝ} {W : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn E (Icc a b))
      (hd : ∀ t ∈ Ioo a b, HasDerivAt E (10 * (100 - E t) - W t) t)
      (hw : ∀ t ∈ Ioo a b, W t ∈ Icc 0 workBound) : Pump E a b
  | join {a b c : ℝ} : Pump E a b → Pump E b c → Pump E a c

theorem Pump.invariant {E : ℝ → ℝ} {a b : ℝ} (hp : Pump E a b)
    (ha : E a ∈ Icc 50 100) : a ≤ b ∧ ∀ t ∈ Icc a b, E t ∈ Icc 50 100 := by
  induction hp with
  | arc hab hc hd hw => exact ⟨hab, fun _ ht => energy_segment hc hd hw ha ht⟩
  | @join a b c _ _ ih ih' =>
    obtain ⟨hab, h⟩ := ih ha
    obtain ⟨hbc, h'⟩ := ih' (h b (right_mem_Icc.mpr hab))
    refine ⟨hab.trans hbc, fun t ht => ?_⟩
    rcases le_total t b with hl | hr
    · exact h t ⟨ht.1, hl⟩
    · exact h' t ⟨hr, ht.2⟩

end HiddenAction.Recovery
