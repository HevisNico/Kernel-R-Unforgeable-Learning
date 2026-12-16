module

public import ArithHasseClear

/-! Below a binary power, its positive Hasse derivatives vanish.
The product rule then differentiates only the other factor. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] [CharP K 2] {n r : ℕ}

theorem flat (g : K[X]) (hr : 0 < r) (hn : r < 2^n) :
    hasseDeriv r (g^(2^n)) = 0 := by
  ext j
  rw [hasseDeriv_coeff,← map_iterateFrobenius_expand 2 g n,coeff_map,
    coeff_expand (Nat.two_pow_pos n)]
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    have hh : (↑((j+r).choose r) : K) = 0 := by
      have hd : (hasseDeriv r (X^(j+r) : K[X])).eval 1 = 0 := by
        rw [← taylor_coeff,taylor_X_pow,hi,mul_comm (2^n) i,pow_mul,← map_iterateFrobenius_expand 2 _ n]
        simp only [coeff_map,coeff_expand (Nat.two_pow_pos n),
          ite_eq_right (Nat.not_dvd_of_pos_of_lt hr hn),map_zero]
      rw [← one_mul (X^(j+r) : K[X]),← C_1, C_mul_X_pow_eq_monomial] at hd
      simpa [hasseDeriv_monomial] using hd
    rw [hh,zero_mul,coeff_zero]
  simp

theorem frozen (g P : K[X]) (hn : r < 2^n) :
    hasseDeriv r (g^(2^n)*P) = g^(2^n)*hasseDeriv r P := by
  rw [hasseDeriv_mul,sum_eq_single (0,r)]
  · simp
  · intro ij hij h
    have he := Finset.mem_antidiagonal.mp hij
    have hp : 0 < ij.1 := by
      by_contra! hz
      exact h (Prod.ext (by omega) (by omega))
    rw [flat _ hp (by omega),zero_mul]
  simp

end BinarySum

end Arithmetic
