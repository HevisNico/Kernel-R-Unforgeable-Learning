module

public import ArithEpochWatch

/-! An epoch may inspect the entire history of earlier boundary
states and lengths when choosing its basis, initial state and transitions. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time

abbrev History (Q : Type) (e T : ℕ) := Fin e → Exit Q T

structure Epochs (I V Q : Type) [AddCommGroup V] [Module F V] (e T : ℕ) where
  next : (i : Fin e) → ((j : Fin e) → j < i → Exit Q T) → Epoch I V Q

namespace Epochs
variable {I V Q : Type} [AddCommGroup V] [Module F V] {e T : ℕ} (D : Epochs I V Q e T)

def run (x : V) (i : Fin e) : Exit Q T :=
  (D.next i (fun j _ => run x j)).result T x
termination_by i.val
decreasing_by exact Fin.lt_def.mp (by assumption)

def stage (y : History Q e T) (i : Fin e) := D.next i (fun j _ => y j)

def simulation (y : History Q e T) (i : Fin e) := (D.stage y i).verifier (y i)

def word (y : History Q e T) (x : V) (i : Fin e) := (D.stage y i).basis.symm x

def accepted (y : History Q e T) (s : Fin e → Option Q) :=
  ∀ i, (D.stage y i).accepts (y i) (s i)

theorem compatible (x : V) (y : History Q e T) :
    (∀ i, y i = (D.stage y i).result T x) ↔ y = D.run x := by
  constructor
  · intro h
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he : D.stage y i = D.stage (D.run x) i :=
        congrArg (D.next i) (funext fun j => funext fun hj => ih j hj)
      rw [h i,he]
      exact (run.eq_1 D x i).symm
  rintro rfl i
  exact run.eq_1 D x i

theorem unique {N : ℕ} (hn : T ≤ N) (x : V) (y : History Q e T) :
    D.accepted y (fun i => (D.simulation y i).state (D.word y x i) N) ↔ y = D.run x := by
  simp only [accepted,simulation,word,Epoch.verifies _ hn,D.compatible]

end Epochs

end Arithmetic
