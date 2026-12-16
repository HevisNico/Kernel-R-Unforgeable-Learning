module

public import ArithHasseTrace

/-! After clearing twice the derivative order, the difference
between differentiating a trace term and freezing it is divisible
by the full trace denominator. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] [CharP K 2] {n j r : ℕ}

theorem piece_dvd (f g P : K[X]) (hj : j ≤ n) :
    g^(2^n) ∣ g^(2*r) * (hasseDeriv r (piece f g n j * P) -
      piece f g n j * hasseDeriv r P) := by
  have hh : 2^j ≤ 2^n := Nat.pow_le_pow_right (by decide) hj
  by_cases hr : r < 2^j
  · have he : piece f g n j = (f * g^(2^(n-j)-1))^(2^j) := by
      rw [piece,mul_pow,← pow_mul,Nat.sub_mul,one_mul,← pow_add,Nat.sub_add_cancel hj]
    rw [he,frozen _ _ hr,sub_self,mul_zero]
    exact dvd_zero _
  rw [mul_sub]
  apply dvd_sub
  · have he := clear g (f^(2^j)*P) (2^n-2^j) r
    have hu := mul_dvd_mul (pow_dvd_pow g (le_of_not_gt hr)) he
    rw [← pow_add,Nat.add_sub_of_le hh,← mul_assoc,← pow_add,← two_mul,
      mul_left_comm (g^(2^n-2^j)) (f^(2^j))] at hu
    rwa [piece,mul_assoc (f^(2^j))]
  rw [piece,← mul_assoc,← mul_assoc,mul_right_comm (g^(2*r)),← pow_add]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow g (by omega)) _) _

theorem trace_dvd (f g P : K[X]) :
    g^(2^n) ∣ g^(2*r) * (hasseDeriv r (numerator f g n * P) -
      numerator f g n * hasseDeriv r P) := by
  rw [numerator,sum_mul,map_sum,sum_mul,← sum_sub_distrib,mul_sum]
  exact Finset.dvd_sum fun _ hj => piece_dvd f g P (Nat.le_of_lt_succ (mem_range.mp hj))

end BinarySum

end Arithmetic
