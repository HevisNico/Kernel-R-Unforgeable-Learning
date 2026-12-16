module

public import ArithHasseDegree

/-! On either trace class, replace each differentiated column by
a polynomial whose degree is independent of its high Frobenius exponent. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] [CharP K 2] [Fintype K] {n B m r : ℕ}

theorem short_column {f g : K[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree = m) (hg' : g ≠ 0)
    (hq : Fintype.card K = 2^(n+1)) (hr : r < 2^n) (v : K) (a : Column n B) :
    ∃ Q : K[X], Q.natDegree ≤ 2^n+B+2*r*m ∧
      ∀ x, (numerator f g n).eval x = g.eval x ^ (2^n) * v →
        g.eval x ^ (2*r) * eval x (hasseDeriv r (column f g a)) =
          g.eval x ^ (2^n)*Q.eval x := by
  let T := branch f g n a.1
  let P := (X : K[X])^a.2.2.val
  let u := if a.1 then (1:K) else v
  have hd : g^(2^n) ∣ g^(2*r)*(hasseDeriv r (T*P) - T*hasseDeriv r P) := by
    unfold T branch
    split
    · rw [frozen _ _ hr,sub_self,mul_zero]
      exact dvd_zero _
    exact trace_dvd f g P
  obtain ⟨Q,hQ,h⟩ := reduce P u hg hg' (branch_degree hf hg a.1) hd
  refine ⟨X^a.2.1.val * Q,?_,?_⟩
  · rw [show P = X^a.2.2.val from rfl,natDegree_X_pow] at hQ
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    omega
  intro x hx
  have hu : T.eval x = g.eval x ^ (2^n) * u := by
    unfold T branch u
    split
    · simp
    exact hx
  have hn : r < 2^(n+1) := by rw [pow_succ]; omega
  rw [column,frozen _ _ hn,eval_mul,eval_pow,← hq,FiniteField.pow_card,eval_mul,
    mul_left_comm,mul_left_comm (g.eval x ^ (2^n))]
  exact congrArg (fun z => eval x (X^a.2.1.val) * z) (h x hu)

end BinarySum

end Arithmetic
