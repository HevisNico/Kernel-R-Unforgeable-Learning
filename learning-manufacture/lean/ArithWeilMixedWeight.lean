module

public import ArithWeilLocal
public import ArithMixed

/-! A multiplicative polynomial weight recording the sum of roots and the product of shifted norms. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J]

def mixedWeight (v : J → K) (ψ : AddChar K ℂ) (P : K[X]) : ℂ :=
  ψ (-P.nextCoeff) * (quadraticChar K (∏ j, (-1)^P.natDegree * P.eval (v j)) : ℂ)

theorem mixed_one (v : J → K) (ψ : AddChar K ℂ) : mixedWeight v ψ 1 = 1 := by
  simp [mixedWeight,nextCoeff,AddChar.map_zero_eq_one]

theorem mixed_mul (v : J → K) (ψ : AddChar K ℂ) : Multiplicative (mixedWeight v ψ) := by
  intro P Q hp hq
  have he (j) : (-1:K)^((P*Q).natDegree) * (P*Q).eval (v j) =
      ((-1)^P.natDegree * P.eval (v j))*((-1)^Q.natDegree * Q.eval (v j)) := by
    rw [natDegree_mul hp.ne_zero hq.ne_zero,pow_add,eval_mul]
    ring
  simp only [mixedWeight,hp.nextCoeff_mul hq,neg_add,AddChar.map_add_eq_mul,he,
    prod_mul_distrib,map_mul,Int.cast_mul]
  ring

omit [Fintype K] [DecidableEq K] in
theorem next_linear (x : K) : (X-C x).nextCoeff = -x := by
  rw [sub_eq_add_neg,← map_neg,nextCoeff_X_add_C]

theorem mixed_linear {p : ℕ} [Fact p.Prime] (c : J → ZMod p) (ψ : AddChar (ZMod p) ℂ)
    (x : ZMod p) :
    mixedWeight (fun j => -c j) ψ (X-C x) = ψ x * (factors c x : ℂ) := by
  simp only [mixedWeight,next_linear,neg_neg,natDegree_X_sub_C,pow_one,eval_sub,eval_X,
    eval_C,neg_one_mul,neg_sub,sub_neg_eq_add,map_prod,Int.cast_prod,factors,character,
    Complex.ofReal_prod,Complex.ofReal_intCast]

end Arithmetic.Weil
