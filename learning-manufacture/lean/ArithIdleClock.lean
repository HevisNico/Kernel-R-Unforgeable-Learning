module

public import ArithIdleEvaluation

/-! A Boolean truth table on m bits can be evaluated with m actual
reads and m+3 states if the layer index is available for free. The
clock still advances by the full number of nodes. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace PreorderClock

theorem realize (m : ℕ) (f : (Fin m → F) → F) :
    Fintype.card (State (Fin m)) = m+3 ∧
    ∃ l : List (Layer (Fin m)), l.length = 2^(m+1)-1 ∧
      ∀ x, run x l none = (some (.inr (f x)),m) := by
  constructor
  · simp [State,F,ZMod.card]
  refine ⟨schedule (List.finRange m) f none,?_,?_⟩
  · have h := layers (List.finRange m) f none
    rw [List.length_finRange] at h
    omega
  intro x
  have he : ∀ y, (∀ i ∈ List.finRange m, y i = x i) → f y = f x := by
    intro y hy
    exact congrArg f (funext fun i => hy i (List.mem_finRange i))
  simpa only [List.length_finRange] using
    evaluate x _ f none none (List.nodup_finRange m) he (Or.inl rfl)

end PreorderClock

end Arithmetic
