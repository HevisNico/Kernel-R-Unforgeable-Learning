module

public import ArithInterleaved

/-! A bit program with fixed replies generates the true run exactly when
its final transcript correct the guess and its polynomial tests pass. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
namespace Interleaved
variable {I Q : Type} {T : ℕ} (D : Interleaved I Q) (a : ℕ)

theorem trajectory (o : Source Q T) (x : I → F) (t : ℕ) :
    legal o ((D.machine a o).state x t).2.val := by
  induction t with
  | zero => trivial
  | succ t ih => exact D.advance_legal a o t _ _ ih

theorem transfer (o z : Source Q T) (x : I → F) (t : ℕ)
    (h : legal z ((D.machine a o).state x t).2.val) :
    (D.machine a z).state x t = (D.machine a o).state x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨hl,he⟩ := D.advance_transfer a o z t ((D.machine a o).state x t)
      (x ((D.machine a o).query t ((D.machine a o).state x t))) h
    rw [Program.state,Program.state,ih hl]
    exact he

theorem correct (x : I → F) (g : Tape Q T a) :
    (legal (D.truth x) g.val ∧ ((D.machine a (proposal g)).state x T).2 = g) ↔
      g = (D.run a T x).2 := by
  constructor
  · rintro ⟨hl,he⟩
    rw [← he] at hl ⊢
    exact congrArg Prod.snd (D.transfer a (proposal g) (D.truth x) x T hl).symm
  rintro rfl
  exact ⟨D.trajectory a _ x T,congrArg Prod.snd
    (D.transfer a (D.truth x) _ x T (replay (D.run a T x).2))⟩

end Interleaved

end Arithmetic
