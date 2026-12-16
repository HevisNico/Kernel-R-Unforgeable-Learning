module

public import ArithEpoch

/-! For a proposed exit layer, a single extra rejecting state suffices
to detect any earlier switch. Padding begins at the recorded layer. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
namespace Epoch
variable {I V Q : Type} [AddCommGroup V] [Module F V] {T : ℕ} (P : Epoch I V Q)

def watch : Program I F (Option Q) where
  start := some P.program.start
  query t q := P.program.query t (q.getD P.program.start)
  step t q u := q.bind (fun s => if P.stop t s then none else some (P.program.step t s u))

theorem watching (x : I → F) (t : ℕ) :
    P.watch.state x t =
      if ∀ j < t, ¬ P.stop j (P.program.state x j) then some (P.program.state x t) else none := by
  induction t with
  | zero => simp [watch,Program.state]
  | succ t ih =>
    rw [Program.state,ih]
    simp only [Nat.forall_lt_succ_right]
    by_cases h : ∀ j < t, ¬ P.stop j (P.program.state x j)
    · by_cases hs : P.stop t (P.program.state x t) <;>
        simp [watch,ite_eq_left h,hs,Program.state]
    simp [watch,h]

def verifier (y : Exit Q T) := P.watch.pad y.1.val

def accepts (y : Exit Q T) (q : Option Q) :=
  q = some y.2 ∧ (y.1.val = T ∨ P.stop y.1.val y.2)

theorem verifies {N : ℕ} (hn : T ≤ N) (x : V) (y : Exit Q T) :
    P.accepts y ((P.verifier y).state (P.basis.symm x) N) ↔ y = P.result T x := by
  rw [← P.ends_iff,accepts,verifier,Program.padded,min_eq_right (by omega),P.watching,endsAt]
  split <;> simp_all

end Epoch

end Arithmetic
