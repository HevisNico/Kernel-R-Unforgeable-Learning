module

public import ArithHasseShort

/-! The two column types are the trace numerator and its denominator.
At a simple pole their orders are zero and half the field size. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] {n B m : ℕ}

abbrev Column (n B : ℕ) := Bool × Fin B × Fin (2^n)

def row (a : Column n B) := a.2.2.val + (if a.1 then 2^n else 0) + 2^(n+1)*a.2.1.val

theorem row_injective : Function.Injective (row (n := n) (B := B)) := by
  rintro ⟨s,j,i⟩ ⟨t,l,k⟩ h
  have he (a : Column n B) : row a % 2^(n+1) =
      a.2.2.val + (if a.1 then 2^n else 0) := by
    rw [row,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    rw [pow_succ]
    split <;> omega
  have hu := congrArg (· % 2^(n+1)) h
  rw [he,he] at hu
  unfold row at h
  rw [hu] at h
  have hj : j = l := Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h))
  subst l
  cases s <;> cases t <;> simp at hu ⊢ <;> omega

def branch (f g : K[X]) (n : ℕ) (s : Bool) :=
  if s then g^(2^n) else numerator f g n

def column (f g : K[X]) (a : Column n B) :=
  (X^a.2.1.val)^(2^(n+1)) * (branch f g n a.1 * X^a.2.2.val)

def combination (f g : K[X]) (w : Column n B → K) :=
  ∑ a, C (w a) * column f g a

theorem branch_degree {f g : K[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree = m)
    (s : Bool) : (branch f g n s).natDegree ≤ 2^n*m := by
  unfold branch
  split
  · rw [natDegree_pow,hg]
  exact numerator_degree hf hg

theorem column_order {f G : K[X]} (hf : f.eval 0 ≠ 0) (hg : G.eval 0 ≠ 0) (a : Column n B) :
    ∃ R : K[X], R.eval 0 ≠ 0 ∧ column f (X*G) a = X^row a * R := by
  have hh : (numerator f (X*G) n).eval 0 ≠ 0 := numerator_at_zero hf (by simp)
  unfold column branch row
  rw [← pow_mul,mul_comm a.2.1.val]
  split
  · refine ⟨G^(2^n),by rw [eval_pow]; exact pow_ne_zero _ hg,?_⟩
    rw [mul_pow,pow_add,pow_add]
    ring
  refine ⟨_,hh,?_⟩
  rw [add_zero,pow_add]
  ring

end BinarySum

end Arithmetic
