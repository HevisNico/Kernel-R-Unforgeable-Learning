import HiddenActionRow

/-!
# Slot traces from a common birth state

A step consumes two masks for one copy, or four for the two copies.
The post-state of each step is the exact pre-state of the next one.
-/

namespace HiddenAction

theorem Trio.ext {α : Type} {v w : Trio α}
    (hu : v.U = w.U) (hv : v.V = w.V) (hr : v.R = w.R) : v = w := by
  cases v; cases w
  simp_all

abbrev Copy := Trio Cell
abbrev Record := Trio Spike

structure Step (s : Copy) (m : Lines) (o : Record) (s' : Copy) : Prop where
  up : Slot s.U (drive m.1) o.U s'.U
  side : Slot s.V (drive m.2) o.V s'.V
  output : Slot s.R (links o.U o.V) o.R s'.R

abbrev Six (α : Type) := Trio α × Trio α
abbrev Network := Six Cell
abbrev Frame := Six Spike
abbrev Stimulus := Lines × Lines

def Trial (s : Network) (i : Stimulus) (o : Frame) (t : Network) : Prop :=
  Step s.1 i.1 o.1 t.1 ∧ Step s.2 i.2 o.2 t.2

inductive Trace {S I O : Type} (R : S → I → O → S → Prop) :
    S → List I → List O → S → Prop where
  | nil (s : S) : Trace R s [] [] s
  | cons {s t u : S} {i : I} {w : List I} {o : O} {l : List O} :
      R s i o t → Trace R t w l u → Trace R s (i :: w) (o :: l) u

def Determinate {S I O : Type} (R : S → I → O → S → Prop) : Prop :=
  ∀ ⦃s i o t o' t'⦄, R s i o t → R s i o' t' → o = o' ∧ t = t'

theorem step_unique : Determinate Step := by
  intro s i o t o' t' h h'
  obtain ⟨hu,hu'⟩ := h.up.unique h'.up
  obtain ⟨hv,hv'⟩ := h.side.unique h'.side
  have hr := h.output
  rw [hu,hv] at hr
  obtain ⟨ha,hb⟩ := hr.unique h'.output
  exact ⟨Trio.ext hu hv ha,Trio.ext hu' hv' hb⟩

theorem trial_unique : Determinate Trial := by
  intro s i o t o' t' h h'
  obtain ⟨ha,hb⟩ := step_unique h.1 h'.1
  obtain ⟨hc,hd⟩ := step_unique h.2 h'.2
  exact ⟨Prod.ext ha hc, Prod.ext hb hd⟩

variable {S I O : Type} {R : S → I → O → S → Prop}

theorem Trace.unique (h : Determinate R) : Determinate (Trace R) := by
  intro s w l t l' t' H H'
  induction H generalizing l' t' with
  | nil => cases H'; exact ⟨rfl,rfl⟩
  | cons e _ ih =>
    cases H' with
    | cons e' r =>
      obtain ⟨rfl,rfl⟩ := h e e'
      obtain ⟨rfl,rfl⟩ := ih r
      exact ⟨rfl,rfl⟩

theorem Trace.append {s t u : S} {v w : List I} {a b : List O}
    (h : Trace R s v a t) (h' : Trace R t w b u) :
    Trace R s (v ++ w) (a ++ b) u := by
  induction h with
  | nil => exact h'
  | cons e _ ih => exact .cons e (ih h')

theorem Trace.length {s t : S} {w : List I} {a : List O} (h : Trace R s w a t) :
    a.length = w.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def duplicate {α : Type} (x : α) : α × α := (x,x)

theorem duplicate_trace {s t : Copy} {w : List Lines} {a : List Record}
    (h : Trace Step s w a t) :
    Trace Trial (duplicate s) (w.map duplicate) (a.map duplicate) (duplicate t) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => refine .cons ?_ ih; exact ⟨e,e⟩

end HiddenAction
