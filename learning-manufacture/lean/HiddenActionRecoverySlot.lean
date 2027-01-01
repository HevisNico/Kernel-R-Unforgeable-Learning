import HiddenActionCrossSlot
import HiddenActionRecoveryWork

/-!
# Within-slot consequences of the nominal recovery law

Check both gates at every time, including the interiors of the drains.
No endpoint update hides a cap contact. After FAST and SLOW every raw
pulse has expired, so the open-admission solution is constant at rest.
-/

noncomputable section

namespace HiddenAction

open Real Set Recovery

namespace Recovery

/-- Count a drain under protection up to a possibly earlier observation time. -/
def coveredAt (r : ℝ → ℝ) (t : ℝ) (fire : Spike) : ℝ :=
  protectedPart (fun u => r (min t u)) fire

def logAt (t a : ℝ) (fire : Spike) : ℝ :=
  8 * (error a t - coveredAt (error a) t fire)

def recoveryAt (t a : ℝ) (fire : Spike) : ℝ :=
  0.5 * coveredAt (mark a) t fire

private theorem error_full {a t : ℝ} (h : a + 1.25 ≤ t) : error a t = 0.075 := by
  have hn : ¬ t ≤ a + 1.10 := by linarith
  simp only [error, released, ite_eq_right hn, ite_eq_left h]
  norm_num

private theorem mark_full {a t : ℝ} (h : a + 0.04 ≤ t) : mark a t = 0.2 := by
  have hn : ¬ t ≤ a + 0.02 := by linarith
  simp only [mark, released, ite_eq_right hn, ite_eq_left h]
  norm_num

private theorem error_range (a t : ℝ) : error a t ∈ Icc 0 0.075 := by
  by_cases he : a + 1.25 ≤ t
  · rw [error_full he]
    exact ⟨by norm_num, le_rfl⟩
  by_cases hs : t ≤ a + 1.10
  · simp [error, released, hs]
    norm_num
  have hd : Drain 0.1 0.025 errorRate (a+1.25 - (a+1.10)) := by
    rw [show a+1.25 - (a+1.10) = 1.25-1.10 by ring]
    exact sensor_schedule.2.2
  have h₀ : 0 ≤ t - (a + 1.10) := by linarith
  have h₁ := hd.first (t - (a + 1.10)) ⟨h₀, by linarith⟩
  unfold error
  rw [hd.released_eq ⟨by linarith, by linarith⟩]
  refine ⟨sub_nonneg.mpr ?_, by linarith⟩
  exact mul_le_of_le_one_right (by norm_num)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr drain_bounds.2.2.2.2.1.le) h₀))

/-- On a spike, MARK and ERROR cause no movement even partway through a drain. -/
theorem Safe.no_movement {a f : ℝ} (s : Safe a f) (t : ℝ) :
    logAt t a (some f) = 0 ∧ recoveryAt t a (some f) = 0 := by
  unfold logAt recoveryAt coveredAt protectedPart
  have h₀ : error a (min t f) = 0 :=
    ite_eq_left ((min_le_right t f).trans s.before_error.le)
  have h₁ : error a (min t (f + protection)) = error a t := by
    rcases le_total t (f + protection) with ht | ht
    · rw [min_eq_left ht]
    · rw [min_eq_right ht, error_full s.error_done.le, error_full (s.error_done.le.trans ht)]
  have h₂ : mark a (min t (f + protection)) = mark a (min t f) := by
    rcases le_total t f with ht | ht
    · rw [min_eq_left ht, min_eq_left (show t ≤ f + protection by
        linarith [protection_bounds.1])]
    · rw [min_eq_right ht, mark_full (le_min (s.mark_done.le.trans ht)
        (by linarith [s.error_done])), mark_full s.mark_done.le]
  simp [h₀, h₁, h₂]

private theorem port_control {u f : Spike} (t : ℝ)
    (hs : On f (fun r => On u (fun a => Safe a r))) :
    delta (logAt t) u f ∈ Icc 0 (delta zDelta u f) ∧ delta (recoveryAt t) u f = 0 := by
  cases u with
  | none => exact ⟨⟨le_rfl, le_rfl⟩, rfl⟩
  | some a =>
    cases f with
    | none =>
      obtain ⟨hl,hu⟩ := error_range a t
      simp only [delta, logAt, recoveryAt, coveredAt, protectedPart, zDelta_none,
        mem_Icc, sub_zero, mul_zero, and_true]
      constructor <;> linarith
    | some f =>
      have h := hs f rfl a rfl
      simp only [delta, h.z_zero, (h.no_movement t).1, (h.no_movement t).2]
      exact ⟨⟨le_rfl, le_rfl⟩, trivial⟩

end Recovery

variable {c c' : Cell} {i : Input} {o : Spike}

private theorem slot_safe (s : Slot c i o c') :
    On o (fun f => On i.1 (fun a => Safe a f) ∧ On i.2 (fun a => Safe a f)) := by
  have h := s.events
  generalize c'.x = x at h
  cases h with
  | silent => exact on_none _
  | fires _ _ l r => exact (on_some _ _).mpr ⟨l, r⟩

/-- Both log-gains and the recovery variable stay strictly below their
caps, even between slot boundaries. The middle port is idle. -/
theorem Slot.no_cap (s : Slot c i o c') (t : ℝ) :
    z c.d.1 + delta (logAt t) i.1 o < log 4 ∧
    z c.d.2 + delta (logAt t) i.2 o < log 4 ∧
    c.b + delta (recoveryAt t) i.1 o + delta (recoveryAt t) i.2 o = 0.08 := by
  have hs := slot_safe s
  obtain ⟨l, l₀⟩ := port_control t (u := i.1) (f := o) (fun f hf => (hs f hf).1)
  obtain ⟨r, r₀⟩ := port_control t (u := i.2) (f := o) (fun f hf => (hs f hf).2)
  rw [l₀, r₀, add_zero, add_zero, s.start.recovery]
  exact ⟨by linarith [s.log₁, l.2, under_cap s.finish.left],
    by linarith [s.log₂, r.2, under_cap s.finish.right], rfl⟩

private theorem expired_port {a : Spike} {f t : ℝ} (n : ℕ)
    (hs : On a (fun u => Safe u f)) (ht : f + protection ≤ t) :
    amp (code n a.isSome) * current (t - ageOrigin a) = 0 := by
  cases a with
  | none => simp [code, amp]
  | some u =>
    have hu := (hs u rfl).expired
    have hh : ¬ (0 ≤ t - u ∧ t - u < 1) := by
      intro h
      linarith [h.2]
    change _ * current (t - u) = 0
    rw [current, ite_eq_right hh, mul_zero]

variable {f : ℝ}

/-- The main unit returns to exactly 0.1 before the end of the slot.
No input remains at reopening, even with arbitrary gains at that time. -/
theorem Slot.reopens_at_rest (s : Slot c i (some f) c') :
    f + protection < 32 ∧ draining 0.25 0.08 (protection - 1) = 0.1 ∧
    ∀ d : Cell, ∀ t ≥ f + protection, admitted d i t = 0 := by
  have he := s.events
  generalize c'.x = x at he
  cases he with
  | fires _ _ l r hopen =>
    refine ⟨hopen, main_schedule.2.hit, ?_⟩
    intro d t ht
    unfold admitted pair mask
    simp only [expired_port d.d.1 l ht, expired_port d.d.2 r ht, add_zero]

/-- At every time after reopening the only solution of the READY equation
starting from zero excess is zero. In particular there is no second firing. -/
theorem Slot.no_second_spike (s : Slot c i (some f) c') {q : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn q (Icc 0 T)) (h₀ : q 0 = 0)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q
      (admitted c' i (f + protection + t) - q t / 2) (Ici t) t) :
    ∀ t ∈ Icc 0 T, q t = 0 ∧ q t < 0.9 := by
  have h : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (-(1/2) * q t) (Ici t) t := by
    intro t ht
    have d := hd t ht
    rw [s.reopens_at_rest.2.2 _ _ (le_add_of_nonneg_right ht.1),
      show 0 - q t / 2 = -(1/2) * q t by ring] at d
    exact d
  intro t ht
  have eq := draining_unique hc h₀ h ht
  rw [eq, draining, zero_mul]
  exact ⟨rfl, by norm_num⟩

private theorem port_freeze {a : Spike} (t : ℝ) (ha : On a (fun u => Safe u f)) :
    delta (logAt t) a (some f) = 0 ∧ delta (recoveryAt t) a (some f) = 0 := by
  cases a with
  | none => exact ⟨rfl, rfl⟩
  | some u => exact (ha u rfl).no_movement t

/-- On any firing slot each of the two outer ports contributes zero
movement up to any time, including before reopening. -/
theorem Slot.frozen (s : Slot c i (some f) c') (t : ℝ) :
    (delta (logAt t) i.1 (some f) = 0 ∧ delta (recoveryAt t) i.1 (some f) = 0) ∧
    (delta (logAt t) i.2 (some f) = 0 ∧ delta (recoveryAt t) i.2 (some f) = 0) := by
  have he := s.events
  generalize c'.x = x at he
  cases he with
  | fires _ _ l r => exact ⟨port_freeze t l, port_freeze t r⟩

private theorem actual_port (n : ℕ) (u : Spike) (t : ℝ) (o : Spike)
    (hs : On o (fun f => On u (fun a => Safe a f))) :
    (if u.isSome then exp (z n + delta (logAt t) u o) else 0) * current (t - ageOrigin u)
    = amp (code n u.isSome) * current (t - ageOrigin u) := by
  cases u with
  | none => simp [code, amp]
  | some a =>
    change exp (z n + logAt t a o) * current (t-a) = amp (n+1) * current (t-a)
    by_cases h : t < a + 1
    · have h₀ : logAt t a o = 0 := by
        cases o with
        | none =>
          have he : error a t = 0 := ite_eq_left (by linarith : t ≤ a + 1.10)
          simp [logAt, coveredAt, protectedPart, he]
        | some f => exact ((hs f rfl a rfl).no_movement t).1
      simp [h₀, exp_z, amp]
    · have he : ¬ (0 ≤ t - a ∧ t - a < 1) := by
        intro ht
        linarith [ht.2]
      simp only [current, ite_eq_right he, mul_zero]

/-- At every instant the true weighted current equals the current
computed with the initial gains, even in a slot that writes. -/
theorem Slot.actual_current (s : Slot c i o c') (t : ℝ) :
    (if i.1.isSome then exp (z c.d.1 + delta (logAt t) i.1 o) else 0) *
        current (t - ageOrigin i.1) +
    (if i.2.isSome then exp (z c.d.2 + delta (logAt t) i.2 o) else 0) *
        current (t - ageOrigin i.2) = admitted c i t := by
  have hs := slot_safe s
  rw [actual_port _ _ _ _ (fun f hf => (hs f hf).1),
    actual_port _ _ _ _ (fun f hf => (hs f hf).2)]
  rfl

private theorem port_finish {u o : Spike} (ha : On u (fun a => 0 ≤ a ∧ a ≤ 2))
    (hs : On o (fun f => On u (fun a => Safe a f))) :
    delta (logAt 32) u o = delta zDelta u o ∧ delta (recoveryAt 32) u o = delta bDelta u o := by
  cases u with
  | none => exact ⟨rfl, rfl⟩
  | some a =>
    cases o with
    | none =>
      have he := error_full (show a + 1.25 ≤ 32 by linarith [(ha a rfl).2])
      norm_num [delta, logAt, recoveryAt, coveredAt, protectedPart, he]
    | some f =>
      have h := hs f rfl a rfl
      simp only [delta, h.z_zero, h.b_zero, (h.no_movement 32).1, (h.no_movement 32).2,
        and_self]

/-- At the next slot boundary the cumulative movements give the exact
terminal log-gains and recovery parameter in the slot relation. -/
theorem Slot.actual_finish (s : Slot c i o c') :
    z c'.d.1 = z c.d.1 + delta (logAt 32) i.1 o ∧
    z c'.d.2 = z c.d.2 + delta (logAt 32) i.2 o ∧
    c'.b = c.b + delta (recoveryAt 32) i.1 o + delta (recoveryAt 32) i.2 o := by
  have hs := slot_safe s
  obtain ⟨l, lb⟩ := port_finish (o := o) s.arrival₁ (fun f hf => (hs f hf).1)
  obtain ⟨r, rb⟩ := port_finish (o := o) s.arrival₂ (fun f hf => (hs f hf).2)
  rw [l, r, lb, rb]
  exact ⟨s.log₁, s.log₂, s.recovery⟩

end HiddenAction
