module

public import AndreevMachineLoop

/-! # A constant-factor simulation of every typed program

The two layout parameters of Code ensure that adjacent subroutines
agree on the binary representation of intermediate values.
-/

@[expose] public section
namespace Andreev.Machine
open Program BitProgram

variable {A B : Type} [Width A] [Width B] {f : A → B} {t : A → ℕ}

theorem compile (c : Code f t) : Compiled f t := by
  induction c with
  | ident => exact identity
  | left => exact projectLeft
  | right => exact projectRight
  | zero => exact constant 0 false rfl
  | flag b => exact constant b b rfl
  | inc => exact increment
  | dec => exact decrement
  | empty =>
    apply checkTop
    intro n a d e
    cases n <;> rfl
  | select => exact branching
  | nil => exact constant [] false rfl
  | push => exact prependItem
  | pop => exact tailList
  | peek => exact peekList
  | done =>
    apply checkTop
    intro l a d e
    cases l <;> rfl
  | pair _ _ h g => exact h.pair g
  | seq _ _ h g => exact h.seq g
  | loop _ _ _ a b c => exact a.loop b c

theorem simulate (h : Fast f) :
    ∃ (P : Program) (k d : ℕ), ∀ x : A, ∀ m ≥ bits x, ∀ a u v : Tape,
    P.Runs (frame (wire x ++ a) u v) (frame (wire (f x) ++ a) u v) (k*(m+1)^d) := by
  obtain ⟨t,_,⟨code⟩,⟨k,d,bound⟩,cost⟩ := h
  obtain ⟨P,hP⟩ := compile code
  refine ⟨P,64*k,d,fun x m hm a u v => (hP x a u v).mono ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((cost x m hm).1.trans (bound m))

end Andreev.Machine
