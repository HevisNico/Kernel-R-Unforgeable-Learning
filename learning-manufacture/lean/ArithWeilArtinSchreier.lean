module

public import ArithWeilQuadraticRough

/-! Artin–Schreier factors have degree p and derivative minus one. Distinct shifts have disjoint roots. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K J : Type} [Field K] [Fintype J] {p : ℕ} [Fact p.Prime]

def artin (p : ℕ) (u : K) := (X^p-X) + C u

theorem artin_degree (u : K) : (artin p u).natDegree = p := by
  have he : (X^p-X : K[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_X,natDegree_X_pow]
    exact (Fact.out : p.Prime).one_lt
  rw [artin,natDegree_add_eq_left_of_natDegree_lt,he]
  rw [he,natDegree_C]
  exact (Fact.out : p.Prime).pos

theorem artin_product_degree (d : J → K) :
    (∏ j, artin p (d j)).natDegree ≤ Fintype.card J*p := by
  refine (natDegree_prod_le _ _).trans ?_
  simp [artin_degree]

variable {M : Type} [Field M] [Algebra K M]

omit [Fact p.Prime] in
theorem artin_simple [CharP M p] {d : J → K} (hd : Function.Injective d)
    (i : J) {a : M} (ha : ((artin p (d i)).map (algebraMap K M)).eval a = 0) :
    ((∏ j, artin p (d j)).map (algebraMap K M)).eval a = 0 ∧
    (derivative ((∏ j, artin p (d j)).map (algebraMap K M))).eval a ≠ 0 := by
  let f := fun j => (artin p (d j)).map (algebraMap K M)
  have he (j) : (f j).eval a = (a^p-a)+algebraMap K M (d j) := by
    simp [f,artin]
  have hi : (f i).eval a = 0 := ha
  have hh : (derivative (f i)).eval a = -1 := by
    simp [f,artin,derivative_sub,derivative_X_pow]
  have hz : (∏ j ∈ univ.erase i, f j).eval a ≠ 0 := by
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj h
    have hu := h.trans hi.symm
    rw [he,he] at hu
    exact (mem_erase.mp hj).1 (hd ((algebraMap K M).injective (add_left_cancel hu)))
  rw [Polynomial.map_prod,← mul_prod_erase _ f (mem_univ i),derivative_mul]
  simp only [eval_add,eval_mul,hi,zero_mul,hh,add_zero]
  exact ⟨trivial,mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hz⟩

end Arithmetic.Weil
