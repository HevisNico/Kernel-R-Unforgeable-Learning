module

public import ArithHassePoints

/-! Use twice a dyadic square-root scale as the multiplicity. The
number of extra Frobenius columns grows linearly with the pole count. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {m t n : ℕ}

theorem room (hm : 0 < m) (ht : 8 ≤ t) (hq : t^2 ≤ 2^(n+1)) :
    2*t ≤ 2^n ∧
    2*t*(2^n+(t+32*m)+2*(2*t)*m+1) < 2*((t+32*m)*2^n) := by
  rw [pow_succ 2 n] at hq
  have he : 2*t ≤ 2^n := by nlinarith
  refine ⟨he,?_⟩
  have hh : t+32*m+2*(2*t)*m+1 ≤ 10*t*m := by nlinarith
  have h := Nat.mul_le_mul_left (2*t) hh
  have hu := Nat.mul_le_mul_right m hq
  have hl : 0 < 2^n*m := by positivity
  nlinarith only [h,hu,hl]

theorem dyadic (n : ℕ) :
    (2^((n+1)/2))^2 ≤ 2^(n+1) ∧ 2^(n+1) ≤ 2*(2^((n+1)/2))^2 := by
  rw [← pow_mul,← pow_succ']
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),Nat.pow_le_pow_right (by decide) (by omega)⟩

end BinarySum

end Arithmetic
