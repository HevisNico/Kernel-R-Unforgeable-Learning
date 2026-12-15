module

public import ArithEliminate

/-! The product over all corners is obtained by duplicating the omitted
coordinate. This identity allows arbitrary finite sets of slots. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Function
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

def box (s : Finset I) (K : (I → A) → ℝ) :=
  𝔼 z, 𝔼 w, ∏ t ∈ s.powerset, K (t.piecewise w z)

omit [Fintype I] [Fintype A] [Nonempty A] in
theorem corners {s : Finset I} {i : I} (hi : i ∉ s) (K : (I → A) → ℝ)
    (z w : I → A) (a b : A) :
    (∏ t ∈ (insert i s).powerset, K (t.piecewise (update w i b) (update z i a))) =
      ∏ t ∈ s.powerset, K (update (t.piecewise w z) i a)*K (update (t.piecewise w z) i b) := by
  rw [prod_powerset_insert hi,prod_mul_distrib]
  congr 1
  · apply prod_congr rfl
    intro t ht
    have hn : i ∉ t := fun h => hi (mem_powerset.mp ht h)
    congr 1
    funext j
    by_cases hj : j = i
    · simp [hj,piecewise,hn]
    simp [piecewise,hj]
  apply prod_congr rfl
  intro t _
  congr 1
  funext j
  by_cases hj : j = i
  · simp [hj,piecewise]
  simp [piecewise,hj]

theorem split_box {s : Finset I} {i : I} (hi : i ∉ s) (K : (I → A) → ℝ) :
    box (insert i s) K =
      𝔼 a, 𝔼 b, box s (fun z => K (update z i a)*K (update z i b)) := by
  unfold box
  rw [resample_at i,expect_comm]
  apply expect_congr rfl
  intro a _
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro z _
  rw [resample_at i,expect_comm]
  simp_rw [corners hi]

end Arithmetic
