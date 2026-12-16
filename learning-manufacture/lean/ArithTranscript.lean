module

public import ArithPreTime

/-! Each recorded question stores its clock, the entering state and the reply.
The list is in reverse chronological order. Missing entries use a sentinel. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {Q : Type} {T a : ℕ}

abbrev Entry (Q : Type) (T : ℕ) := Fin T × Q × F
abbrev Tape (Q : Type) (T a : ℕ) := {l : List (Entry Q T) // l.length ≤ a}

def slots (g : Tape Q T a) (i : Fin a) := g.val[i.val]?

theorem slots_injective : Function.Injective (slots (Q := Q) (T := T) (a := a)) := by
  intro g h e
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < a
  · exact congrFun e ⟨i,hi⟩
  rw [List.getElem?_eq_none (g.property.trans (Nat.le_of_not_gt hi)),
      List.getElem?_eq_none (h.property.trans (Nat.le_of_not_gt hi))]

variable [Fintype Q]

instance tapeFinite : Fintype (Tape Q T a) := Fintype.ofInjective slots slots_injective

theorem tape_card : Fintype.card (Tape Q T a) ≤ (T*(Fintype.card Q*2)+1)^a := by
  refine (Fintype.card_le_of_injective slots slots_injective).trans_eq ?_
  simp only [Fintype.card_fun,Fintype.card_option,Entry,Fintype.card_prod,
    Fintype.card_fin,ZMod.card]

end Interleaved

end Arithmetic
