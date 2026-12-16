module

public import ArithTranscript

/-! An answer source sees the layer, entering state and past transcript.
A record determines a source that replays its own answers in order. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {Q : Type} {T a : ℕ}

abbrev Source (Q : Type) (T : ℕ) := Fin T → Q → List (Entry Q T) → F

def legal (o : Source Q T) : List (Entry Q T) → Prop
  | [] => True
  | e::l => legal o l ∧ o e.1 e.2.1 l = e.2.2

def proposal (g : Tape Q T a) : Source Q T :=
  fun _ _ l => (g.val.reverse[l.length]?.map (·.2.2)).getD 0

theorem suffix_legal (g : Tape Q T a) (l extra : List (Entry Q T))
    (h : g.val = extra ++ l) : legal (proposal g) l := by
  induction l generalizing extra with
  | nil => trivial
  | cons e l ih =>
    refine ⟨ih (extra ++ [e]) (by simp [h]),?_⟩
    simp only [proposal,h,List.reverse_append,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    rw [List.getElem?_append_right (by simp)]
    simp

theorem replay (g : Tape Q T a) : legal (proposal g) g.val :=
  suffix_legal g g.val [] rfl

end Interleaved

end Arithmetic
