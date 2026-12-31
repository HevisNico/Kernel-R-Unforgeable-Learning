import HiddenActionPlan
import HiddenActionRecovery
import HiddenActionCross
import HiddenActionBounds

/-!
# A slot on the two active ports

The endpoint must satisfy the two log-gain equations and the recovery
equation computed from the covered portions of the drains on pages 3 and 6.
-/

noncomputable section

namespace HiddenAction

open Real Recovery

abbrev Spike := Option ℝ
abbrev Input := Spike × Spike

/-- State at a slot boundary. The middle port is idle throughout. -/
@[ext] structure Cell where
  d : Dose
  x : ℝ
  b : ℝ

def rest (d : Dose) : Cell := ⟨d, 0, 0.08⟩

def z (n : ℕ) : ℝ := log 0.3 + 0.6 * n

theorem exp_z (n : ℕ) : exp (z n) = gain n := by
  rw [z, exp_add, exp_log (by norm_num : (0:ℝ) < 0.3), gain]

theorem gain_pos (n : ℕ) : 0 < gain n :=
  mul_pos (by norm_num) (exp_pos _)

theorem gain_mono : Monotone gain := by
  intro i j hij
  unfold gain
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by norm_num))) (by norm_num)

theorem under_cap {n : ℕ} (hn : n ≤ 3) : z n < log 4 := by
  rw [← exp_lt_exp, exp_z, exp_log (by norm_num : (0:ℝ) < 4)]
  exact (gain_mono hn).trans_lt gain_lt_four

def params (c : Cell) : ℝ × ℝ × ℝ × ℝ := (z c.d.1, log 1.2, z c.d.2, c.b)

structure Valid (c : Cell) : Prop where
  left : c.d.1 ≤ 3
  right : c.d.2 ≤ 3
  lo : 0 ≤ c.x
  hi : c.x ≤ 0.000001
  recovery : c.b = 0.08

theorem valid_rest {d : Dose} (h : d.1 ≤ 3 ∧ d.2 ≤ 3) : Valid (rest d) :=
  ⟨h.1, h.2, le_rfl, by norm_num [rest], rfl⟩

def mask (i : Input) : Mask := (i.1.isSome, i.2.isSome)

def drive (m : Mask) : Input :=
  (if m.1 then some 0 else none, if m.2 then some 0 else none)

@[simp] theorem mask_drive (m : Mask) : mask (drive m) = m := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def amp (k : ℕ) : ℝ := if k = 0 then 0 else gain (k-1)

theorem amp_nn (k : ℕ) : 0 ≤ amp k := by
  unfold amp
  split
  · exact le_rfl
  · exact (gain_pos _).le

def ageOrigin (a : Spike) : ℝ := a.getD 0

def profile (c : Cell) (i : Input) : ℝ → ℝ :=
  let p := pair c.d (mask i)
  charge c.x (amp p.1) (amp p.2) (ageOrigin i.1) (ageOrigin i.2)

def On (a : Spike) (P : ℝ → Prop) : Prop := ∀ t, a = some t → P t

@[simp] theorem on_none (P : ℝ → Prop) : On none P := by simp [On]

@[simp] theorem on_some (t : ℝ) (P : ℝ → Prop) : On (some t) P ↔ P t := by simp [On]

def delta (d : ℝ → Spike → ℝ) (a f : Spike) : ℝ :=
  match a with
  | none => 0
  | some t => d t f

/-- Pulses end before the first write in the silent case. On a firing
branch all pulses have expired by reopening. -/
inductive Events (c : Cell) (i : Input) : Spike → ℝ → Prop where
  | silent (lt : ∀ t, 0 ≤ t → profile c i t < 0.9)
      (timing : On i.1 (fun s => On i.2 (fun t => s + 1 < t + 1.10 ∧ t + 1 < s + 1.10))) :
      Events c i none (profile c i 32)
  | fires (f : ℝ) (first : First (profile c i) f)
      (left : On i.1 (fun a => Safe a f)) (right : On i.2 (fun a => Safe a f))
      (opens : f + protection < 32) :
      Events c i (some f) 0

structure Slot (c : Cell) (i : Input) (o : Spike) (c' : Cell) : Prop where
  start : Valid c
  arrival₁ : On i.1 (fun t => 0 ≤ t ∧ t ≤ 2)
  arrival₂ : On i.2 (fun t => 0 ≤ t ∧ t ≤ 2)
  events : Events c i o c'.x
  log₁ : z c'.d.1 = z c.d.1 + delta zDelta i.1 o
  log₂ : z c'.d.2 = z c.d.2 + delta zDelta i.2 o
  recovery : c'.b = c.b + delta bDelta i.1 o + delta bDelta i.2 o
  finish : Valid c'

variable {c c' c'' : Cell} {i : Input} {o o' : Spike}

theorem Events.unique {x x' : ℝ} (e : Events c i o x) (e' : Events c i o' x') :
    o = o' ∧ x = x' := by
  cases e with
  | silent h =>
    cases e' with
    | silent => exact ⟨rfl,rfl⟩
    | fires f hf => exact False.elim ((h f hf.1).ne hf.2.1)
  | fires f hf =>
    cases e' with
    | silent h => exact False.elim ((h f hf.1).ne hf.2.1)
    | fires g hg => exact ⟨congrArg some (hf.unique hg), rfl⟩

private theorem z_inj : Function.Injective z := by
  intro i j h
  have hh : (i : ℝ) = j := by unfold z at h; linarith
  exact_mod_cast hh

theorem Slot.unique (s : Slot c i o c') (t : Slot c i o' c'') :
    o = o' ∧ c' = c'' := by
  obtain ⟨rfl,hx⟩ := s.events.unique t.events
  exact ⟨rfl, Cell.ext (Prod.ext (z_inj (s.log₁.trans t.log₁.symm))
    (z_inj (s.log₂.trans t.log₂.symm))) hx (s.recovery.trans t.recovery.symm)⟩

private theorem protected_zero {a : Spike} {f : ℝ} (ha : On a (fun t => Safe t f)) :
    delta zDelta a (some f) = 0 ∧ delta bDelta a (some f) = 0 := by
  cases a with
  | none => exact ⟨rfl,rfl⟩
  | some t => exact ⟨(ha t rfl).z_zero, (ha t rfl).b_zero⟩

theorem slot_fire {f : ℝ} (hc : Valid c)
    (h₁ : On i.1 (fun t => 0 ≤ t ∧ t ≤ 2)) (h₂ : On i.2 (fun t => 0 ≤ t ∧ t ≤ 2))
    (hf : First (profile c i) f) (ht : f ≤ 3)
    (l : On i.1 (fun t => 0.04 < f - t ∧ f - t < 1))
    (r : On i.2 (fun t => 0.04 < f - t ∧ f - t < 1)) :
    Slot c i (some f) (rest c.d) := by
  have hl : On i.1 (fun t => Safe t f) :=
    fun t he => safe_of_age (l t he).1 (l t he).2
  have hr : On i.2 (fun t => Safe t f) :=
    fun t he => safe_of_age (r t he).1 (r t he).2
  obtain ⟨zl, bl⟩ := protected_zero hl
  obtain ⟨zr, br⟩ := protected_zero hr
  refine ⟨hc, h₁, h₂, .fires f hf hl hr (reopens ht), ?_, ?_, ?_,
    valid_rest ⟨hc.left, hc.right⟩⟩
  · rw [zl, add_zero]; rfl
  · rw [zr, add_zero]; rfl
  · rw [bl, br, add_zero, add_zero, hc.recovery]; rfl

end HiddenAction
