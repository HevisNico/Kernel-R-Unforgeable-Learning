module

public import ArithHassePoints
public import ArithAuxLeading

/-! Hasse derivatives of order below a prime power leave the corresponding Frobenius factor unchanged. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {n r : ℕ}

theorem flat (g : K[X]) (hr : 0 < r) (hn : r < p^n) :
    hasseDeriv r (g^(p^n)) = 0 := by
  ext j
  rw [hasseDeriv_coeff,← map_iterateFrobenius_expand p g n,coeff_map,
    coeff_expand (pow_pos (Fact.out : p.Prime).pos n)]
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    have hh : (↑((j+r).choose r) : K) = 0 := by
      have hd : (hasseDeriv r (X^(j+r) : K[X])).eval 1 = 0 := by
        rw [← taylor_coeff,taylor_X_pow,hi,mul_comm (p^n) i,pow_mul,← map_iterateFrobenius_expand p _ n]
        simp only [coeff_map,coeff_expand (pow_pos (Fact.out : p.Prime).pos n),
          ite_eq_right (Nat.not_dvd_of_pos_of_lt hr hn),map_zero]
      rw [← one_mul (X^(j+r) : K[X]),← C_1, C_mul_X_pow_eq_monomial] at hd
      simpa [hasseDeriv_monomial] using hd
    rw [hh,zero_mul,coeff_zero]
  simp

theorem frozen (g P : K[X]) (hn : r < p^n) :
    hasseDeriv r (g^(p^n)*P) = g^(p^n)*hasseDeriv r P := by
  rw [hasseDeriv_mul,sum_eq_single (0,r)]
  · simp
  · intro ij hij h
    have he := Finset.mem_antidiagonal.mp hij
    have hp : 0 < ij.1 := by
      by_contra! hz
      exact h (Prod.ext (by omega) (by omega))
    rw [flat _ hp (by omega),zero_mul]
  simp

end Arithmetic.Weil
