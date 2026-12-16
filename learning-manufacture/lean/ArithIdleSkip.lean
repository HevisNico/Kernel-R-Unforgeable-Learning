module

public import ArithIdleSchedule

/-! The program preserves a completed answer throughout a suffix.
Waiting for the right child skips the whole left subtree without reading. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace PreorderClock
variable {I : Type} [DecidableEq I]

omit [DecidableEq I] in
theorem finished (x : I → F) (l : List (Layer I)) (b : F) :
    run x l (some (.inr b)) = (some (.inr b),0) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [run,visit,ready,ih]

theorem wait (x : I → F) (l : List I) (f : (I → F) → F) (w : Option I) (i : I)
    (hi : i ∉ l) (hw : w ≠ some i) :
    run x (schedule l f w) (some (.inl i)) = (some (.inl i),0) := by
  induction l generalizing f w with
  | nil => simp [schedule,run,visit,ready,hw]
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    have h₀ := ih (fun y => f (Function.update y j 0)) none hi.2 (by simp)
    have h₁ := ih (fun y => f (Function.update y j 1)) (some j) hi.2
      (by simp [Ne.symm hi.1])
    simp [schedule,run,visit,ready,hw,append,h₀,h₁]

end PreorderClock

end Arithmetic
