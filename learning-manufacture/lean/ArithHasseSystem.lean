module

public import ArithHasseRow

/-! Solve a homogeneous array of bounded polynomial conditions over
the finite field by comparing the number of inputs and outputs. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K A : Type} [Field K] [Fintype K] [Fintype A] {D L : ℕ}

def applyRow (Q : A → K[X]) (w : A → K) := ∑ a, C (w a) * Q a

theorem solve (Q : Fin D → A → K[X]) (hq : ∀ i a, (Q i a).natDegree < L)
    (hd : D*L < Fintype.card A) :
    ∃ w : A → K, w ≠ 0 ∧ ∀ i, applyRow (Q i) w = 0 := by
  let h := fun (w : A → K) (i : Fin D) (j : Fin L) => (applyRow (Q i) w).coeff j.val
  have hc : Fintype.card (Fin D → Fin L → K) < Fintype.card (A → K) := by
    simp only [Fintype.card_fun,Fintype.card_fin]
    rw [← pow_mul,mul_comm L]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hd
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt h hc
  refine ⟨v-w,sub_ne_zero.mpr hne,?_⟩
  intro i
  have hu : applyRow (Q i) (v-w) = applyRow (Q i) v - applyRow (Q i) w := by
    simp only [applyRow,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]
  ext j
  by_cases hj : j < L
  · rw [hu,coeff_sub,sub_eq_zero.mpr (congrFun (congrFun he i) ⟨j,hj⟩),coeff_zero]
  rw [applyRow,finsetSum_coeff,coeff_zero]
  apply sum_eq_zero
  intro a _
  exact coeff_eq_zero_of_natDegree_lt
    ((natDegree_C_mul_le _ _).trans_lt ((hq i a).trans_le (le_of_not_gt hj)))

end BinarySum

end Arithmetic
