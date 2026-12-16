module

public import ArithHasseDefect

/-! Divide out the common denominator before imposing a derivative
condition. Its remaining degree depends on the derivative order
and the number of poles, not on the field size. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] {n m r : ℕ}

theorem reduce {g T : K[X]} (P : K[X]) (v : K) (hg : g.natDegree = m) (hg' : g ≠ 0)
    (ht : T.natDegree ≤ 2^n*m)
    (hd : g^(2^n) ∣ g^(2*r)*(hasseDeriv r (T*P) - T*hasseDeriv r P)) :
    ∃ Q : K[X], Q.natDegree ≤ P.natDegree + 2*r*m ∧
      ∀ x, T.eval x = g.eval x ^ (2^n) * v →
        g.eval x ^ (2*r) * eval x (hasseDeriv r (T*P)) = g.eval x ^ (2^n)*Q.eval x := by
  obtain ⟨R,hr⟩ := hd
  have hl : R.natDegree ≤ P.natDegree + 2*r*m := by
    by_cases hz : R = 0
    · simp [hz]
    have he := congrArg natDegree hr
    rw [natDegree_mul (pow_ne_zero _ hg') hz,natDegree_pow,hg] at he
    have hu := natDegree_mul_le (p := g^(2*r)) (q := hasseDeriv r (T*P) - T*hasseDeriv r P)
    rw [he,natDegree_pow,hg] at hu
    have hv := natDegree_sub_le (hasseDeriv r (T*P)) (T*hasseDeriv r P)
    have := natDegree_hasseDeriv_le (T*P) r
    have := natDegree_hasseDeriv_le P r
    have := natDegree_mul_le (p := T) (q := P)
    have := natDegree_mul_le (p := T) (q := hasseDeriv r P)
    omega
  refine ⟨R + C v * (g^(2*r)*hasseDeriv r P),?_,?_⟩
  · apply (natDegree_add_le _ _).trans
    refine max_le hl ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
    rw [natDegree_pow,hg]
    have := natDegree_hasseDeriv_le P r
    omega
  intro x hx
  have he := congrArg (eval x) hr
  simp only [eval_mul,eval_pow,eval_sub,hx] at he
  simp only [Polynomial.eval_add,eval_mul,eval_pow,eval_C]
  linear_combination he

end BinarySum

end Arithmetic
