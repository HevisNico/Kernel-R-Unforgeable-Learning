module

public import ArithTraceClass

/-! Put a chosen simple pole at the origin and use a common monic
denominator. All remaining linear factors are nonzero there. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K J : Type} [Field K] [DecidableEq J] {s : Finset J} {v c : J → K} {i : J}

def denom (s : Finset J) (v : J → K) := ∏ j ∈ s, (X + C (v j))
def top (s : Finset J) (v c : J → K) := ∑ j ∈ s, C (c j) * denom (s.erase j) v

omit [DecidableEq J] in
theorem denom_degree (s : Finset J) (v : J → K) : (denom s v).natDegree = s.card := by
  rw [denom,natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C,sum_const,smul_eq_mul,mul_one]

theorem top_degree (s : Finset J) (v c : J → K) : (top s v c).natDegree ≤ s.card := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [denom_degree]
  exact card_le_card (erase_subset _ _)

theorem split_denom (hi : i ∈ s) (v : J → K) :
    denom s v = (X+C (v i)) * denom (s.erase i) v :=
  (mul_prod_erase _ _ hi).symm

theorem pole (hi : i ∈ s) (hv : Set.InjOn v s) (hz : v i = 0) (hc : c i ≠ 0) :
    denom s v = X * denom (s.erase i) v ∧ (denom (s.erase i) v).eval 0 ≠ 0 ∧
      (top s v c).eval 0 ≠ 0 := by
  have he : (denom (s.erase i) v).eval 0 ≠ 0 := by
    simp only [denom,eval_prod,Polynomial.eval_add,eval_X,eval_C,zero_add]
    refine prod_ne_zero_iff.mpr ?_
    intro j hj h
    obtain ⟨hne,hs⟩ := mem_erase.mp hj
    exact hne (hv hs hi (h.trans hz.symm))
  refine ⟨by rw [split_denom hi,hz,map_zero,add_zero],he,?_⟩
  rw [top,eval_finsetSum,sum_eq_single_of_mem i hi]
  · rw [eval_mul,eval_C]
    exact mul_ne_zero hc he
  intro j _ hj
  rw [split_denom (mem_erase.mpr ⟨hj.symm,hi⟩)]
  simp [hz]

end BinarySum

end Arithmetic
