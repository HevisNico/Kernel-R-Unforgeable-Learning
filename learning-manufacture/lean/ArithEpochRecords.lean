module

public import ArithEpochs

/-! A proposed history fixes all bases and transitions. Each epoch then
has a unique block record. The product of its checks enforces the full
collection of records and the colouring conditions together. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
namespace Epochs
variable {I V Q : Type} [AddCommGroup V] [Module F V] [Fintype I] [DecidableEq I]
  {e T r : ℕ} (D : Epochs I V Q e T) (B m : ℕ)

abbrev Cuts (Q : Type) (e r : ℕ) := Fin e → Program.Record (Option Q) r 0

def cuts (y : History Q e T) (x : V) : Cuts Q e r :=
  fun i => (D.simulation y i).actual B noMarks noMarks (D.word y x i)

def good (y : History Q e T) (c : Fin r → Bool) (x : V) :=
  ∀ i, keep ((D.simulation y i).path B (D.word y x i)) m c

def checks (y : History Q e T) (g : Cuts Q e r) (c : Fin r → Bool) (x : V) :=
  ∏ i, check (D.simulation y i) B m (g i) c (D.word y x i)

theorem checks_eq (y : History Q e T) (g : Cuts Q e r) (c : Fin r → Bool) (x : V) :
    D.checks B m y g c x = ind (g = D.cuts B y x ∧ D.good B m y c x) := by
  let p := fun i => g i = D.cuts B y x i ∧
    keep ((D.simulation y i).path B (D.word y x i)) m c
  have he : (g = D.cuts B y x ∧ D.good B m y c x) ↔ ∀ i, p i := by
    simp only [p,good,funext_iff,forall_and]
  rw [he]
  change ∏ i, ind (p i) = _
  by_cases h : ∀ i, p i
  · simp [ind,h]
  rw [ind,ite_eq_right h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (by simp [ind,hi])

def exits (y : History Q e T) (g : Cuts Q e r) :=
  D.accepted y (fun i => (D.simulation y i).before (g i) r)

omit [Fintype I] in
theorem exits_iff (hT : T ≤ r*B) (y : History Q e T) (x : V) :
    D.exits y (D.cuts (r := r) B y x) ↔ y = D.run x := by
  simp only [exits,cuts,Program.before_actual _ _ _ _ _ _ le_rfl]
  exact D.unique hT x y

end Epochs

end Arithmetic
