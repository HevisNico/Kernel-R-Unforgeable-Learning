module

public import ArithWeilTranslation

/-! Interpolation at distinct places. One perturbation changes
a single value. Its square times a linear factor changes a single
first derivative while preserving every value. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K J : Type} [Field K] {s : Finset J} {v : J → K} {i j : J}

def basisPoly (s : Finset J) (v : J → K) (i : J) :=
  ∏ j ∈ s.erase i, (X-C (v j))

theorem basis_degree (v : J → K) (hi : i ∈ s) :
    (basisPoly s v i).natDegree ≤ s.card - 1 := by
  refine natDegree_prod_le _ _ |>.trans ?_
  simp [card_erase_of_mem hi]

theorem basis_nonzero (hv : Set.InjOn v s) (hi : i ∈ s) :
    (basisPoly s v i).eval (v i) ≠ 0 := by
  rw [basisPoly,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_sub,eval_X,eval_C]
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact sub_ne_zero.mpr fun h => hne (hv hj hi h.symm)

theorem basis_zero (v : J → K) (hj : j ∈ s) (hne : j ≠ i) :
    (basisPoly s v i).eval (v j) = 0 := by
  rw [basisPoly,eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hne,hj⟩) (by simp)

def adjust (s : Finset J) (v : J → K) (i : J) (b : K) :=
  C (b/((basisPoly s v i).eval (v i))^2) * ((X-C (v i))*(basisPoly s v i)^2)

theorem adjust_degree (v : J → K) (hi : i ∈ s) (b : K) :
    (adjust s v i b).natDegree ≤ 2*s.card-1 := by
  have hh := basis_degree v hi
  have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_X_sub_C,natDegree_pow]
  omega

theorem adjust_zero (v : J → K) (i : J) (b : K) (hj : j ∈ s) :
    (adjust s v i b).eval (v j) = 0 := by
  by_cases h : j = i
  · simp [adjust,h]
  simp [adjust,basis_zero v hj h]

theorem adjust_derivative (hv : Set.InjOn v s) (hi : i ∈ s) (b : K) (hj : j ∈ s) :
    (derivative (adjust s v i b)).eval (v j) = if j = i then b else 0 := by
  by_cases h : j = i
  · subst j
    simp [adjust,derivative_mul,div_mul_cancel₀ _ (pow_ne_zero 2 (basis_nonzero hv hi))]
  simp [adjust,derivative_mul,derivative_pow,h,basis_zero v hj h]

end Arithmetic.Weil
