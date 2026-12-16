module

public import ArithEpochRecords

/-! Expand the retained output over the candidate histories and cuts.
The exit predicate and the output are constant on each proposed record. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {I V Q : Type} [AddCommGroup V] [Module F V] [Fintype I] [DecidableEq I] [Fintype Q]
  {e T r : ℕ} (D : Epochs I V Q e T) (out : History Q e T → ℝ) (B m : ℕ)

def retained (c : Fin r → Bool) (x : V) :=
  if D.good B m (D.run x) c x then out (D.run x) else 0

def weight (y : History Q e T) (g : Cuts Q e r) := if D.exits y g then out y else 0

omit [Fintype I] [DecidableEq I] [Fintype Q] in
theorem weight_le (unit : ∀ y, |out y| ≤ 1) (y : History Q e T) (g : Cuts Q e r) :
    |D.weight out y g| ≤ 1 := by
  unfold weight
  split
  · exact unit _
  simp

theorem expand (hT : T ≤ r*B) (f : V → ℝ) (c : Fin r → Bool) (x : V) :
    f x * D.retained out B m c x =
      ∑ y, ∑ g, D.weight out y g * (f x * D.checks B m y g c x) := by
  have he (y : History Q e T) :
      ∑ g, D.weight out y g * (f x * D.checks B m y g c x) =
        if y = D.run x ∧ D.good B m y c x then f x * out y else 0 := by
    rw [sum_eq_single (D.cuts B y x)]
    · by_cases h : y = D.run x <;> by_cases hu : D.good B m y c x <;>
        simp only [weight,D.exits_iff B hT,checks_eq,ind,true_and] <;> simp [h,hu,mul_comm]
    · intro g _ h
      simp [checks_eq,ind,h]
    simp
  simp_rw [he]
  rw [sum_eq_single (D.run x)]
  · by_cases h : D.good B m (D.run x) c x <;> simp [retained,h]
  · intro y _ h
    simp [h]
  simp

end Epochs

end Arithmetic
