import HiddenActionDefs

/-!
# The two lesson orders and the finite part of the slot induction

The rows of the page 4 table are computed from the masks. The checks below
record which analytic estimates a row needs. The link to the continuous
charges is proved in the training modules.
-/

namespace HiddenAction

abbrev Dose := ℕ × ℕ
abbrev Mask := Bool × Bool
abbrev Lines := Mask × Mask

/-- The order of the fields is the order of the named cells in one copy. -/
structure Trio (α : Type) where
  U : α
  V : α
  R : α
  deriving DecidableEq

def Trio.map {α β : Type} (f : α → β) (z : Trio α) : Trio β :=
  ⟨f z.U, f z.V, f z.R⟩

abbrev Plan := Trio Dose

inductive Lesson where
  | A | B | C | D | E
  deriving DecidableEq

open Lesson

def first : Mask := (true, false)
def last : Mask := (false, true)
def both : Mask := (true, true)

def lines : Lesson → Lines
  | A => (first, first)
  | B => (first, last)
  | C => (last, first)
  | D => (last, last)
  | E => (both, both)

/-- False is history 1 and true is history 2. -/
def prefix8 : Bool → List Lesson
  | false => [A,A,B,E,A,C,C,D]
  | true  => [A,A,C,E,A,B,B,D]

def finalLesson (x : Bool) : Lesson := if x then C else B

def history (x : Bool) := prefix8 x ++ [finalLesson x]

theorem same_lessons : (history false).Perm (history true) := by
  decide

/-- A positive code is one plus the number of doses on a pulsed port.
The code zero is reserved for an absent pulse. -/
def code (n : ℕ) (on : Bool) : ℕ := if on then n+1 else 0

def pair (d : Dose) (m : Mask) : Dose := (code d.1 m.1, code d.2 m.2)

abbrev Small (p : Dose) : Prop :=
  (p.1 ≤ 3 ∧ p.2 ≤ 2) ∨ (p.1 ≤ 2 ∧ p.2 ≤ 3)

abbrev Single (p : Dose) : Prop := p = (4,0) ∨ p = (0,4)

abbrev Mixed (p : Dose) : Prop := p = (4,1) ∨ p = (1,4)

abbrev Joint (p : Dose) : Prop := p = (3,4) ∨ p = (4,3)

abbrev UpOK (p : Dose) : Prop := Small p ∨ Single p ∨ Mixed p

def flag (p : Dose) : Bool := decide (4 ≤ p.1 ∨ 4 ≤ p.2)

def outMask (d : Plan) (m : Lines) : Mask :=
  (flag (pair d.U m.1), flag (pair d.V m.2))

abbrev Eligible (d : Plan) (m : Lines) : Prop :=
  UpOK (pair d.U m.1) ∧ UpOK (pair d.V m.2) ∧
  (Small (pair d.R (outMask d m)) ∨ Joint (pair d.R (outMask d m))) ∧
  (outMask d m = both → Single (pair d.U m.1) ∧ Single (pair d.V m.2))

def write (d : Dose) (m : Mask) : Dose :=
  (d.1 + m.1.toNat, d.2 + m.2.toNat)

def advance (d : Dose) (m : Mask) : Dose :=
  if flag (pair d m) then d else write d m

def next (d : Plan) (m : Lines) : Plan :=
  ⟨advance d.U m.1, advance d.V m.2, advance d.R (outMask d m)⟩

def ready : Plan := ⟨(0,0), (0,0), (0,0)⟩

def finalR (x : Bool) : Dose := if x then (3,2) else (2,3)

def trained (x : Bool) : Plan := ⟨(3,3), (3,3), finalR x⟩

def checkRows (d : Plan) : List Lesson → Bool
  | [] => true
  | a :: w => decide (Eligible d (lines a)) && checkRows (next d (lines a)) w

def learn (d : Plan) : List Lesson → Plan
  | [] => d
  | a :: w => learn (next d (lines a)) w

theorem rows (x : Bool) : checkRows ready (prefix8 x) = true ∧
    learn ready (prefix8 x) = trained x := by
  cases x <;> decide

theorem ninth (x : Bool) :
    Eligible (trained x) (lines (finalLesson x)) ∧
    outMask (trained x) (lines (finalLesson x)) = both ∧
    flag (pair (trained x).R both) = true ∧
    next (trained x) (lines (finalLesson x)) = trained x := by
  cases x <;> decide

end HiddenAction
