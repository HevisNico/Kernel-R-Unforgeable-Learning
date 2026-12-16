module

public import ArithWeilFactor

/-! The logarithmic derivative of each normalized linear term
is a geometric series. The product rule sums these series formally. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open PowerSeries

def series (a : ℂ) : PowerSeries ℂ := mk (fun n => -a^(n+1))

theorem log_term (a : ℂ) :
    derivative (1 - C a*X : PowerSeries ℂ) = series a * (1 - C a*X) := by
  rw [map_sub,derivative_one,Derivation.leibniz,derivative_X,derivative_C]
  simp only [smul_eq_mul,mul_zero,mul_one,add_zero,zero_sub]
  rw [mul_sub,mul_one,← mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [series]
  | succ n =>
    rw [map_neg,coeff_C,ite_eq_right (Nat.succ_ne_zero _),map_sub,coeff_succ_mul_X,
      coeff_mul_C,series,coeff_mk,coeff_mk,pow_succ _ (n+1)]
    ring

theorem log_product {I : Type} (a : I → ℂ) (s : Finset I) :
    derivative (∏ i ∈ s, (1-C (a i)*X : PowerSeries ℂ)) =
      (∑ i ∈ s, series (a i)) * ∏ i ∈ s, (1-C (a i)*X) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,Derivation.leibniz,log_term,ih,smul_eq_mul,smul_eq_mul]
    ring

end Arithmetic.Weil
