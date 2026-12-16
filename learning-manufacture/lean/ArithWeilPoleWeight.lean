module

public import ArithWeilSlope
public import ArithTraceParity

/-! The additive weight of a monic polynomial is the sign of
a weighted sum of its logarithmic derivatives. A polynomial meeting
a pole contributes zero. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Exposure
variable {K J : Type} [Field K] {s : Finset J} {v : J → K} {i j : J} [Algebra F K] {c : J → K} {χ : Mask K}

def regular (s : Finset J) (v : J → K) (P : K[X]) := ∀ j ∈ s, P.eval (v j) ≠ 0

def polePhase (s : Finset J) (v c : J → K) (P : K[X]) := ∑ j ∈ s, c j*slope P (v j)

def poleWeight (s : Finset J) (v c : J → K) (χ : Mask K) (P : K[X]) : ℂ :=
  if regular s v P then (sign (χ (polePhase s v c P)) : ℂ) else 0

theorem pole_unit (s : Finset J) (v c : J → K) (χ : Mask K) :
    poleWeight s v c χ 1 = 1 := by
  simp [poleWeight,regular,polePhase,slope,Exposure.sign_zero]

theorem pole_mul (s : Finset J) (v c : J → K) (χ : Mask K) :
    Multiplicative (poleWeight s v c χ) := by
  intro P Q _ _
  have he : regular s v (P*Q) ↔ regular s v P ∧ regular s v Q := by
    simp [regular,forall_and]
  by_cases hp : regular s v P
  · by_cases hq : regular s v Q
    · have hh : polePhase s v c (P*Q) = polePhase s v c P + polePhase s v c Q := by
        rw [polePhase,polePhase,polePhase,← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        rw [slope_mul (hp j hj) (hq j hj),mul_add]
      simp only [poleWeight,he,hp,hq,and_self,↓reduceIte,hh,map_add,Exposure.sign_add,
        Complex.ofReal_mul]
    simp [poleWeight,he,hq]
  simp [poleWeight,he,hp]

theorem pole_linear (s : Finset J) (v c : J → K) (χ : Mask K) (x : K) :
    poleWeight s v c χ (X-C x) = if ∀ j ∈ s, x+v j ≠ 0 then
      (sign (χ (∑ j ∈ s, c j*(x+v j)⁻¹)) : ℂ) else 0 := by
  have he (j) : v j - x = x + v j := by rw [sub_eq_add_neg,Arithmetic.neg_self,add_comm]
  simp only [poleWeight,regular,eval_sub,eval_X,eval_C,he,polePhase,slope,
    derivative_sub,derivative_X,derivative_C,sub_zero,eval_one,one_div]

end Arithmetic.Weil
