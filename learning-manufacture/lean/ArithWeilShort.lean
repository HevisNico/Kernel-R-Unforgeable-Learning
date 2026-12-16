module

public import ArithWeilLeading

/-! After clearing the lost factors, each Hasse derivative on a fixed quadratic level is represented by a short polynomial. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
open CharacterSum (Key initial)
variable {K : Type} [Field K] {q B m : ℕ}
variable {p n r D : ℕ} [Fact p.Prime] [CharP K p]

theorem short_column {f : K[X]} (hf : f.natDegree ≤ m) (hz : f ≠ 0)
    (hq : q = p^n) (hr : r < q) (b v : K) (a : Key q B) :
    ∃ Q : K[X], Q.natDegree ≤ q/2+B+r*m ∧
      ∀ x, x^q = x+b → f.eval x ^ (q/2) = v →
        f.eval x ^ r * eval x (hasseDeriv r (column f a)) = Q.eval x := by
  let P := (X : K[X])^a.2.2.val
  let k := CharacterSum.exponent a
  let u := if a.1 then v else 1
  obtain ⟨R,hR⟩ := BinarySum.clear f P k r
  have hd : R.natDegree ≤ a.2.2.val + r*m := by
    by_cases h : R = 0
    · simp [h]
    have hl := natDegree_mul_le (p := f^r) (q := hasseDeriv r (f^k*P))
    rw [hR,natDegree_mul (pow_ne_zero _ hz) h,natDegree_pow f r] at hl
    have := natDegree_hasseDeriv_le (f^k*P) r
    have := natDegree_mul_le (p := f^k) (q := P)
    have := Nat.mul_le_mul_left r hf
    have hp : P.natDegree = a.2.2.val := natDegree_X_pow _
    omega
  refine ⟨(X+C b)^a.2.1.val * (C u * R),?_,?_⟩
  · refine natDegree_mul_le.trans ((Nat.add_le_add_left (natDegree_C_mul_le _ _) _).trans ?_)
    rw [natDegree_pow,natDegree_X_add_C,mul_one]
    omega
  intro x hx hv
  have hu : f.eval x ^ k = u := by
    unfold k CharacterSum.exponent u
    split
    · exact hv
    exact pow_zero _
  have he := congrArg (eval x) hR
  simp only [eval_mul,eval_pow,hu] at he
  have hs : ∀ g T : K[X], hasseDeriv r (g^q*T) = g^q*hasseDeriv r T := by
    rw [hq]
    exact fun g T => frozen g T (hr.trans_eq hq)
  rw [column,hs,eval_mul,eval_pow,eval_pow,eval_X,← pow_mul,mul_comm _ q,pow_mul,hx,
    mul_left_comm,he,eval_mul,eval_pow,eval_add,eval_X,eval_C,eval_mul,eval_C]

end Arithmetic.Weil
