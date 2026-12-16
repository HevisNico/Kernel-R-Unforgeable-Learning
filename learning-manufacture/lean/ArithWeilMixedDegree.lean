module

public import ArithWeilMixedWeight

/-! Interpolation at a single shift forces all coefficients above the number of shifts to vanish. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J]

theorem mixed_degree [Nonempty J] (ho : ringChar K ≠ 2) {v : J → K}
    (hv : Function.Injective v) (ψ : AddChar K ℂ) (n : ℕ) (hn : Fintype.card J < n) :
    totals (mixedWeight v ψ) n = 0 := by
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one ho
  have hz : u ≠ 0 := by
    intro h
    simp [h] at hu
  let i := Classical.arbitrary J
  let H := C ((u-1)/(basisPoly univ v i).eval (v i)) * basisPoly univ v i
  have hd : H.natDegree < n-1 := by
    have hc := (natDegree_C_mul_le ((u-1)/(basisPoly univ v i).eval (v i)) _).trans
      (basis_degree v (mem_univ i))
    rw [card_univ] at hc
    have := Fintype.card_pos (α := J)
    exact hc.trans_lt (by omega)
  have hi : 1+H.eval (v i) = u := by
    unfold H
    rw [eval_mul,eval_C,div_mul_cancel₀ _ (basis_nonzero hv.injOn (mem_univ _))]
    ring
  apply vanish (hi.symm ▸ hz : 1+H.eval (v i) ≠ 0) (by omega)
  intro P hp
  obtain ⟨hm,he⟩ := mem_monics.mp hp
  have ht := (move_monic (v i) hm (H := H) (by omega)).2
  have hc : (move (v i) H P).nextCoeff = P.nextCoeff := by
    rw [nextCoeff,nextCoeff,ht]
    have hl := (natDegree_C_mul_le (P.eval (v i)) H).trans_lt hd
    rw [move,coeff_add,he,coeff_eq_zero_of_natDegree_lt hl,add_zero]
  have hh : (∏ j, (-1)^P.natDegree * (move (v i) H P).eval (v j)) =
      u * ∏ j, (-1)^P.natDegree * P.eval (v j) := by
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (-1)^P.natDegree *
      P.eval (v j)) (mem_univ i),move_eval,hi,← mul_assoc u]
    congr 1
    · ring
    apply prod_congr rfl
    intro j hj
    simp [move,H,basis_zero v (mem_univ j) (mem_erase.mp hj).1]
  rw [mixedWeight,mixedWeight,hc,ht,hh,map_mul,hu]
  simp

end Arithmetic.Weil
