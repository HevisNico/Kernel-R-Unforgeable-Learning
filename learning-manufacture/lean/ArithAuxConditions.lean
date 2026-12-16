module

public import ArithAuxDerivative

/-! At a point of prescribed quadratic character every derivative
condition reduces to a polynomial of low degree in the point. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p B : ℕ} [Fact p.Prime]

def value (u : ZMod p) (a : Key p B) := if a.1 then u else 1

def condition (f : (ZMod p)[X]) (u : ZMod p) (w : Key p B → ZMod p) (r : ℕ) :=
  ∑ a, C (w a) * (X^a.2.1.val * C (value u a) * jet f a r)

theorem jet_degree {f : (ZMod p)[X]} (hf : f.natDegree ≤ 32) (a : Key p B) (r : ℕ) :
    (jet f a r).natDegree ≤ a.2.2.val + 32*r := by
  induction r with
  | zero => simp [jet]
  | succ r ih =>
    rw [jet]
    refine natDegree_add_le _ _ |>.trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_derivative_le (jet f a r)
      omega
    rw [← map_sub]
    refine natDegree_mul_le.trans ?_
    have := (natDegree_C_mul_le (((exponent a:ℕ) : ZMod p) - r) (derivative f)).trans
      (natDegree_derivative_le f)
    omega

theorem condition_degree {f : (ZMod p)[X]} (hf : f.natDegree ≤ 32)
    (u : ZMod p) (w : Key p B → ZMod p) (r : ℕ) :
    (condition f u w r).natDegree ≤ p/2+B+32*r := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have := jet_degree hf a r
  have hh : (X^a.2.1.val * C (value u a)).natDegree ≤ a.2.1.val := by
    refine natDegree_mul_le.trans ?_
    simp
  omega

theorem condition_eval (f : (ZMod p)[X]) {u x : ZMod p} (hx : f.eval x ^ (p/2) = u)
    (w : Key p B → ZMod p) (r : ℕ) :
    (condition f u w r).eval x =
      f.eval x ^ r * (derivative^[r] (auxiliary f w)).eval x := by
  rw [← eval_pow,← eval_mul,auxiliary,iterate_derivative_sum,mul_sum,condition,eval_finsetSum,
    eval_finsetSum]
  apply sum_congr rfl
  intro a _
  have hv : f.eval x ^ exponent a = value u a := by
    unfold exponent value
    split <;> simp [hx]
  rw [iterate_derivative_C_mul,mul_left_comm (f^r),jet_identity]
  simp only [eval_mul,eval_C,eval_pow,eval_X,ZMod.pow_card,hv]

end CharacterSum

end Arithmetic
