import HiddenActionRecoveryPhases

/-!
# Work budget for the three-port cell

The main unit admits the weighted currents in READY, discharges in FAST,
and costs 1.1 in SLOW. Each auxiliary either admits the raw sensor current
or pays its drain, plus any active movement. The estimate allows independent
actuation gates, covering both cap contact and protection.
-/

noncomputable section

namespace HiddenAction.Recovery

open Real Set

/-- A negative age represents a port with no ongoing pulse. -/
theorem current_bounds (u : ℝ) : current u ∈ Icc 0 alpha := by
  have ha : 0 < alpha := Real.log_pos (by norm_num)
  unfold current
  split
  · rename_i h
    exact ⟨mul_nonneg ha.le (exp_pos _).le, mul_le_of_le_one_right ha.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) h.1))⟩
  · exact ⟨le_rfl, ha.le⟩

inductive MainMode where
  | ready
  | fast (charge : Icc (0 : ℝ) 1)
  | slow

inductive SensorMode where
  | ready
  | mark (charge : Icc (0 : ℝ) 1) (actuate : Bool)
  | silent (charge : Icc (0 : ℝ) 0.8)
  | error (charge : Icc (0 : ℝ) 0.1) (actuate : Bool)

structure Port where
  age : ℝ
  weight : Icc (0 : ℝ) 4
  mode : SensorMode

/-- The MARK movement is half the drain. The ERROR movement is eight
times the drain. Both movements are zero when their gates are closed. -/
def sensorWork (p : Port) : ℝ :=
  match p.mode with
  | .ready => sensor * current p.age
  | .mark m on => (if on then 1.5 else 1) * (markRate * m)
  | .silent m => silentRate * m
  | .error m on => (if on then 9 else 1) * (errorRate * m)

def mainWork (p : Fin 3 → Port) : MainMode → ℝ
  | .ready => ∑ i, (p i).weight.val * current (p i).age
  | .fast q => alpha * q
  | .slow => 1.1

def work (q : MainMode) (p : Fin 3 → Port) : ℝ :=
  mainWork p q + ∑ i, sensorWork (p i)

private theorem mark_lower : 10 < markRate := by
  unfold markRate
  rw [lt_div_iff₀ (by norm_num), log_div (by norm_num) (by norm_num), log_four_eq]
  linarith [log_five_gt_d9, log_two_lt_d9]

private theorem sensorWork_bounds (p : Port) :
    sensorWork p ∈ Icc 0 (sensor * alpha + 1.5 * markRate + 0.8 * errorRate) := by
  have ha : 0 < alpha := log_pos (by norm_num)
  have he := drain_bounds.2.2.2.2.1
  have hc := mul_pos sensor_bounds.1 ha
  unfold sensorWork
  cases p.mode with
  | ready =>
    have h := current_bounds p.age
    refine ⟨mul_nonneg sensor_bounds.1.le h.1, ?_⟩
    linarith [mul_le_mul_of_nonneg_left h.2 sensor_bounds.1.le, mark_lower]
  | mark m on =>
    have hm := drain_bounds.1
    have hl := mul_nonneg hm.le m.property.1
    have hu := mul_le_of_le_one_right hm.le m.property.2
    cases on <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith
  | silent m =>
    have hs := drain_bounds.2.2.1
    have hu := mul_le_mul_of_nonneg_left m.property.2 hs.le
    refine ⟨mul_nonneg hs.le m.property.1, ?_⟩
    linarith [drain_bounds.2.2.2.1, mark_lower]
  | error m on =>
    have hl := mul_nonneg he.le m.property.1
    have hu := mul_le_mul_of_nonneg_left m.property.2 he.le
    cases on <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith [drain_bounds.2.2.2.2.2, mark_lower]

private theorem triple_bounds {f : Fin 3 → ℝ} {M : ℝ}
    (h : ∀ i, f i ∈ Icc 0 M) : (∑ i, f i) ∈ Icc 0 (3 * M) := by
  refine ⟨Finset.sum_nonneg fun i _ => (h i).1, ?_⟩
  exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => M)
    (fun i _ => (h i).2)).trans_eq (by simp)

private theorem mainWork_bounds (q : MainMode) (p : Fin 3 → Port) :
    mainWork p q ∈ Icc 0 ((3 * 4 + 1) * alpha + 1.1) := by
  have ha : 0 < alpha := log_pos (by norm_num)
  cases q with
  | ready =>
    have h : ∀ i, (p i).weight.val * current (p i).age ∈ Icc 0 (4 * alpha) := by
      intro i
      have hw := (p i).weight.property
      have hc := current_bounds (p i).age
      exact ⟨mul_nonneg hw.1 hc.1, mul_le_mul hw.2 hc.2 hc.1 (by norm_num)⟩
    exact ⟨(triple_bounds h).1, (triple_bounds h).2.trans (by linarith)⟩
  | fast x =>
    refine ⟨mul_nonneg ha.le x.property.1, ?_⟩
    unfold mainWork
    linarith [mul_le_of_le_one_right ha.le x.property.2]
  | slow =>
    unfold mainWork
    exact ⟨by norm_num, by linarith⟩

/-- Every instantaneous choice of phases satisfies the bound used by
the integrating-factor argument. -/
theorem work_bounds (q : MainMode) (p : Fin 3 → Port) :
    work q p ∈ Icc 0 workBound := by
  have h := mainWork_bounds q p
  have g := triple_bounds fun i => sensorWork_bounds (p i)
  unfold work
  refine ⟨add_nonneg h.1 g.1, ?_⟩
  unfold workBound
  linarith [h.2, g.2]

theorem pump_arc {a b : ℝ} {E : ℝ → ℝ} (q : ℝ → MainMode) (p : ℝ → Fin 3 → Port)
    (hab : a ≤ b) (hc : ContinuousOn E (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt E (10 * (100 - E t) - work (q t) (p t)) t) :
    Pump E a b :=
  Pump.arc hab hc hd fun _ _ => work_bounds _ _

end HiddenAction.Recovery
