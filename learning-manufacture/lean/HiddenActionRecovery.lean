import HiddenActionDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Admitted doses in a nominal slot

*When can a hidden past still choose an action?*, pages 3 and 6.
Each port's cumulative released charge is initial minus current charge
during the drain. Differences at the entrance and exit of protection
give exactly the charge released while the main unit is protected.
-/

noncomputable section

namespace HiddenAction.Recovery

open Real

/-- FAST at rate log 4 followed by SLOW at the nominal recovery rate. -/
def protection : ℝ := 1 + log (5 / 2) / 0.08

theorem protection_bounds : 12 < protection ∧ protection < 13 := by
  unfold protection
  rw [Real.log_div (by norm_num) (by norm_num), show (0.08 : ℝ) = 2 / 25 by norm_num,
    div_div_eq_mul_div]
  constructor
  · linarith [log_five_gt_d9, log_two_lt_d9]
  · linarith [log_five_lt_d9, log_two_gt_d9]

theorem reopens {f : ℝ} (hf : f ≤ 3) : f + protection < 32 := by
  linarith [protection_bounds.2]

def markRate : ℝ := log (5 / 4) / 0.02

def silentRate : ℝ := log 8 / 1.06

def errorRate : ℝ := log 4 / 0.15

/-- Released charge up to time t in one exponential drain from x to y. -/
def released (x y rate start finish t : ℝ) : ℝ :=
  if t ≤ start then 0 else if finish ≤ t then x - y
  else x - x * exp (-rate * (t - start))

def mark (a : ℝ) : ℝ → ℝ := released 1 0.8 markRate (a + 0.02) (a + 0.04)

def error (a : ℝ) : ℝ → ℝ := released 0.1 0.025 errorRate (a + 1.10) (a + 1.25)

/-- Part of a cumulative drain received during FAST or SLOW. -/
def protectedPart (r : ℝ → ℝ) (fire : Option ℝ) : ℝ :=
  match fire with
  | none => 0
  | some f => r (f + protection) - r f

/-- Whole ERROR drain less the part received under protection, before caps. -/
def zDelta (a : ℝ) (fire : Option ℝ) : ℝ :=
  8 * ((0.1 - 0.025) - protectedPart (error a) fire)

/-- The MARK drain contributes to recovery only under protection. -/
def bDelta (a : ℝ) (fire : Option ℝ) : ℝ :=
  0.5 * protectedPart (mark a) fire

@[simp] theorem zDelta_none (a : ℝ) : zDelta a none = 0.6 := by
  norm_num [zDelta, protectedPart]

@[simp] theorem bDelta_none (a : ℝ) : bDelta a none = 0 := by
  norm_num [bDelta, protectedPart]

/-- Every active port has completed MARK at firing. Its entire ERROR
phase is inside protection, and no part of its pulse survives reopening. -/
structure Safe (a f : ℝ) : Prop where
  mark_done : a + 0.04 < f
  pulse_live : f < a + 1
  before_error : f < a + 1.10
  error_done : a + 1.25 < f + protection
  expired : a + 1 < f + protection

theorem safe_of_age {a f : ℝ} (h : 0.04 < f - a) (h' : f - a < 1) :
    Safe a f := by
  have hp := protection_bounds.1
  constructor <;> linarith

theorem Safe.z_zero {a f : ℝ} (s : Safe a f) : zDelta a (some f) = 0 := by
  have h₁ : ¬ f + protection ≤ a + 1.10 := by linarith [s.error_done]
  simp only [zDelta, protectedPart, error, released, ite_eq_right h₁, ite_eq_left s.error_done.le,
    ite_eq_left s.before_error.le]
  ring

theorem Safe.b_zero {a f : ℝ} (s : Safe a f) : bDelta a (some f) = 0 := by
  have h₁ : ¬ f + protection ≤ a + 0.02 := by linarith [s.error_done]
  have h₂ : a + 0.04 ≤ f + protection := by linarith [s.error_done]
  have h₃ : ¬ f ≤ a + 0.02 := by linarith [s.mark_done]
  simp only [bDelta, protectedPart, mark, released, ite_eq_right h₁, ite_eq_left h₂, ite_eq_right h₃,
    ite_eq_left s.mark_done.le]
  ring

/-- In a silent slot with closely spaced arrivals, both pulses have
ended before either ERROR gate opens. -/
theorem silent_order {a b : ℝ} (h : |a - b| ≤ 0.011) :
    a + 1 < b + 1.10 ∧ b + 1 < a + 1.10 := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  constructor <;> linarith

/-- At rest after reopening, with neither input active, the READY equation
has zero excess for all remaining times. -/
theorem no_refire (u : ℝ) : charge 0 0 0 0 0 u = 0 := by simp [charge]

end HiddenAction.Recovery
