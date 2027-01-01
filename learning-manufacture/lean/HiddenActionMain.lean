import HiddenActionCommand
import HiddenActionRecoverySlot

/-!
# When can a hidden past still choose an action?

Theorem 1 (page 5, PR #167). The two possible pasts are permutations
of nine simultaneous lessons on two copies of the same three cells.
All dates in a frame are relative to its common slot start. The
continuation word may mix old and new letters in any order.

The state of the trace consists of the main excess charges and learned
parameters at slot boundaries. The sensor cycles, the main recovery and
the invariant keeping the energy gates open are checked separately in
the recovery modules. No equality of the internal energies is needed.
-/

noncomputable section

namespace HiddenAction

open Recovery

inductive Letter where
  | old (a : Lesson)
  | ask (q : Bool)

open Letter

def input : Letter → Stimulus
  | old a => duplicate (lines a)
  | ask q => command q

/-- Each component gives a single date, including the later output. -/
def dates (x : Bool) : Letter → Six ℝ
  | old a => duplicate (ordinary a)
  | ask q => choice x q

def movie (x : Bool) (w : List Letter) : List Frame :=
  w.map fun a => record (dates x a)

def parametersAt (c : Cell) (i : Input) (o : Spike) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (z c.d.1 + delta (logAt t) i.1 o, Real.log 1.2, z c.d.2 + delta (logAt t) i.2 o,
    c.b + delta (recoveryAt t) i.1 o + delta (recoveryAt t) i.2 o)

def Fixed (c : Cell) (i : Input) (o : Spike) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 32, parametersAt c i o t = params c

theorem Slot.fixed {c c' : Cell} {i : Input} {f : ℝ} (s : Slot c i (some f) c') :
    Fixed c i (some f) := by
  intro t _
  obtain ⟨⟨zl,bl⟩,zr,br⟩ := s.frozen t
  simp only [parametersAt, params, zl, zr, bl, br, add_zero]

def AllFixed (s : Copy) (m : Lines) (o : Record) : Prop :=
  Fixed s.U (drive m.1) o.U ∧ Fixed s.V (drive m.2) o.V ∧ Fixed s.R (links o.U o.V) o.R

theorem Step.fixed {s t : Copy} {m : Lines} {r : Trio ℝ}
    (h : Step s m (emit r) t) : AllFixed s m (emit r) :=
  ⟨h.up.fixed, h.side.fixed, h.output.fixed⟩

theorem one_slot (x : Bool) (a : Letter) :
    Trial (memory x) (input a) (record (dates x a)) (memory x) := by
  cases a with
  | old a => exact ⟨replay x a,replay x a⟩
  | ask q => exact command_trial x q

theorem no_plasticity (x : Bool) (a : Letter) :
    AllFixed (memory x).1 (input a).1 (record (dates x a)).1 ∧
    AllFixed (memory x).2 (input a).2 (record (dates x a)).2 :=
  ⟨Step.fixed (r := (dates x a).1) (one_slot x a).1,
   Step.fixed (r := (dates x a).2) (one_slot x a).2⟩

theorem continue_word (x : Bool) (w : List Letter) :
    Trace Trial (memory x) (w.map input) (movie x w) (memory x) := by
  induction w with
  | nil => exact .nil _
  | cons a w ih => exact .cons (one_slot x a) ih

theorem exact_continuation (x : Bool) (w : List Letter) (o : List Frame) (t : Network) :
    Trace Trial (memory x) (w.map input) o t ↔ o = movie x w ∧ t = memory x := by
  constructor
  · intro h
    exact Trace.unique trial_unique h (continue_word x w)
  · rintro ⟨rfl,rfl⟩
    exact continue_word x w

/-- The same training record works for all continuations of a given history.
The biconditional gives both existence and uniqueness from birth. -/
theorem from_birth (x : Bool) :
    ∃ l : List Frame, l.length = 9 ∧
      ∀ (w : List Letter) (o : List Frame) (s : Network),
        Trace Trial start (training x ++ w.map input) o s ↔
          o = l ++ movie x w ∧ s = memory x := by
  obtain ⟨l,h⟩ := train x
  refine ⟨l,h.length.trans (by cases x <;> rfl),?_⟩
  intro w o s
  have he := h.append (continue_word x w)
  constructor
  · exact fun g => Trace.unique trial_unique g he
  · rintro ⟨rfl,rfl⟩
    exact he

/-- Theorem 1. False labels history 1, command P and the right winner. -/
theorem theorem1 :
    (training false).Perm (training true) ∧
    (∀ x, ∃ l : List Frame, l.length = 9 ∧
      ∀ (w : List Letter) (o : List Frame) (s : Network),
        Trace Trial start (training x ++ w.map input) o s ↔
          o = l ++ movie x w ∧ s = memory x) ∧
    (∀ x a, Trial (memory x) (input a) (record (dates x a)) (memory x) ∧
      AllFixed (memory x).1 (input a).1 (record (dates x a)).1 ∧
      AllFixed (memory x).2 (input a).2 (record (dates x a)).2) ∧
    (∀ a, dates false (old a) = dates true (old a)) ∧
    (∀ q, Wins q (dates false (ask q)) 0.12 ∧ Wins (!q) (dates true (ask q)) 0.12) :=
  ⟨same_training, from_birth, fun x a => ⟨one_slot x a,no_plasticity x a⟩,
    fun _ => rfl, opposite⟩

end HiddenAction
