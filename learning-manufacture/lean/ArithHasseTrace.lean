module

public import ArithHassePower

/-! Clear the trace of f/g with the common denominator g^(2^n).
At a pole the last summand is the only one that survives. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] {n m : ℕ}

def piece (f g : K[X]) (n j : ℕ) := f^(2^j) * g^(2^n-2^j)

def numerator (f g : K[X]) (n : ℕ) := ∑ j ∈ range (n+1), piece f g n j

theorem piece_degree {f g : K[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree = m)
    {j : ℕ} (hj : j ≤ n) : (piece f g n j).natDegree ≤ 2^n*m := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow,natDegree_pow,hg]
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ hf) _).trans_eq ?_
  rw [← add_mul,Nat.add_sub_of_le hh]

theorem numerator_degree {f g : K[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree = m) :
    (numerator f g n).natDegree ≤ 2^n*m := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact piece_degree hf hg (Nat.le_of_lt_succ (mem_range.mp hj))

theorem numerator_at_zero {f g : K[X]} (hf : f.eval 0 ≠ 0) (hg : g.eval 0 = 0) :
    (numerator f g n).eval 0 ≠ 0 := by
  rw [numerator,eval_finsetSum,sum_eq_single n]
  · simpa [piece] using pow_ne_zero (2^n) hf
  · intro j hj hn
    have hu : 2^j < 2^n := Nat.pow_lt_pow_right (by decide) (by
      have := mem_range.mp hj
      omega)
    simp [piece,hg,zero_pow (Nat.sub_ne_zero_of_lt hu)]
  simp

theorem evaluate (f g : K[X]) (n : ℕ) {x : K} (hg : g.eval x ≠ 0) :
    (numerator f g n).eval x =
      g.eval x ^ (2^n) * ∑ j ∈ range (n+1), (f.eval x / g.eval x)^(2^j) := by
  rw [numerator,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hh : 2^j ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [piece,eval_mul,eval_pow,eval_pow,pow_sub₀ _ hg hh,div_pow]
  ring

end BinarySum

end Arithmetic
