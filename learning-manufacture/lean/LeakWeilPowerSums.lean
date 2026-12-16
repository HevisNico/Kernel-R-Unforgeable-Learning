module

public import ArithWeilConjugates
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! Power sums of the roots of a monic polynomial, read off from the
logarithmic derivative of its reversal. They add under multiplication,
evaluate to powers on linear factors and to relative traces on orbit
polynomials. Adding a multiple of a single monomial shifts exactly one
power sum of order at most its codegree. -/
@[expose] public section
noncomputable section
namespace Leak.Weil
open Finset
open scoped BigOperators Classical

open Polynomial

variable {K : Type} [Field K]

/-- The series `-t R'(t) / R(t)`. -/
def logSeries (R : K[X]) : PowerSeries K :=
  ((-(X * derivative R) : K[X]) : PowerSeries K) * (R : PowerSeries K)⁻¹

/-- The `k`-th power sum of the roots of `P`, through the reversed polynomial. -/
def psum (k : ℕ) (P : K[X]) : K := PowerSeries.coeff k (logSeries P.reverse)

theorem logSeries_mul {R S : K[X]} (hR : R.coeff 0 ≠ 0) (hS : S.coeff 0 ≠ 0) :
    logSeries (R*S) = logSeries R + logSeries S := by
  have hr : (R : PowerSeries K) * (R : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_coe]; exact hR)
  have hs : (S : PowerSeries K) * (S : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_coe]; exact hS)
  unfold logSeries
  rw [derivative_mul,Polynomial.coe_mul R S,PowerSeries.mul_inv_rev]
  simp only [Polynomial.coe_neg,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_X]
  linear_combination (-(PowerSeries.X*(derivative R : PowerSeries K))*(R : PowerSeries K)⁻¹)*hs +
    (-(PowerSeries.X*(derivative S : PowerSeries K))*(S : PowerSeries K)⁻¹)*hr

theorem psum_mul {P Q : K[X]} (hP : P.Monic) (hQ : Q.Monic) (k : ℕ) :
    psum k (P*Q) = psum k P + psum k Q := by
  rw [psum,reverse_mul_of_domain,logSeries_mul,map_add]
  · rfl
  · rw [coeff_zero_reverse,hP.leadingCoeff]; exact one_ne_zero
  · rw [coeff_zero_reverse,hQ.leadingCoeff]; exact one_ne_zero

theorem psum_one (k : ℕ) : psum k (1 : K[X]) = 0 := by
  have h : (1 : K[X]).reverse = 1 := by
    rw [reverse,natDegree_one,reflect_one,pow_zero]
  simp [psum,h,logSeries]

theorem constantCoeff_logSeries (R : K[X]) : PowerSeries.constantCoeff (logSeries R) = 0 := by
  rw [logSeries,map_mul,constantCoeff_coe,coeff_neg,coeff_X_mul_zero,neg_zero,zero_mul]

theorem psum_zero (P : K[X]) : psum 0 P = 0 := by
  rw [psum,PowerSeries.coeff_zero_eq_constantCoeff_apply,constantCoeff_logSeries]

theorem geometric_inv (x : K) :
    ((1 - C x * X : K[X]) : PowerSeries K)⁻¹ = PowerSeries.mk (fun n => x^n) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  simp only [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
  have he : PowerSeries.mk (fun n => x^n) * (1 - PowerSeries.C x * PowerSeries.X) =
      PowerSeries.mk (fun n => x^n) -
        PowerSeries.X * (PowerSeries.C x * PowerSeries.mk (fun n => x^n)) := by ring
  rw [he]
  ext n
  rcases n with _ | m
  · simp [PowerSeries.coeff_one]
  rw [map_sub,PowerSeries.coeff_mk,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk,PowerSeries.coeff_one]
  simp [pow_succ']

theorem reverse_linear (x : K) : (X - C x : K[X]).reverse = 1 - C x * X := by
  rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_C,pow_one]
  congr 1
  have h := reflect_C_mul_X_pow (R := K) 1 1 (c := 1)
  rw [C_1,one_mul,pow_one,revAt_le le_rfl,Nat.sub_self,pow_zero,one_mul] at h
  exact h

theorem psum_linear (x : K) {k : ℕ} (hk : 1 ≤ k) : psum k (X - C x) = x^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [psum,reverse_linear,logSeries,geometric_inv]
  have he : (-(X * derivative (1 - C x * X)) : K[X]) = C x * X := by
    simp [derivative_mul]
  rw [he,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk,pow_succ']

/-! ### Base change -/

theorem map_inv_series {L : Type} [Field L] (φ : K →+* L) (A : PowerSeries K) :
    PowerSeries.map φ A⁻¹ = (PowerSeries.map φ A)⁻¹ := by
  by_cases h : PowerSeries.constantCoeff A = 0
  · have h1 : A⁻¹ = 0 := PowerSeries.inv_eq_zero.mpr h
    have h2 : (PowerSeries.map φ A)⁻¹ = 0 := PowerSeries.inv_eq_zero.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,h,map_zero])
    rw [h1,h2,map_zero]
  have hc : PowerSeries.constantCoeff (PowerSeries.map φ A) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero φ).mpr h
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc,← map_mul,PowerSeries.inv_mul_cancel _ h,map_one]

theorem psum_map {L : Type} [Field L] (φ : K →+* L) (P : K[X]) (k : ℕ) :
    psum k (P.map φ) = φ (psum k P) := by
  have hr : (P.map φ).reverse = P.reverse.map φ := by
    rw [reverse,reverse,natDegree_map,reflect_map]
  rw [psum,psum,hr,logSeries,logSeries,derivative_map,← map_X φ,← Polynomial.map_mul,
    ← Polynomial.map_neg,polynomial_map_coe,polynomial_map_coe,← map_inv_series,← map_mul,
    PowerSeries.coeff_map]

theorem psum_prod {ι : Type} (s : Finset ι) (y : ι → K) {k : ℕ} (hk : 1 ≤ k) :
    psum k (∏ i ∈ s, (X - C (y i))) = ∑ i ∈ s, y i ^ k := by
  induction s using Finset.induction_on with
  | empty => simp [psum_one]
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,psum_mul (monic_X_sub_C _)
      (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _),psum_linear _ hk,ih]

/-- On an orbit polynomial the power sums are relative traces. -/
theorem psum_orbit {L : Type} [Fintype K] [Field L] [Fintype L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (x : L) {k : ℕ} (hk : 1 ≤ k) :
    psum k (Arithmetic.Weil.orbitPoly K x) = Algebra.trace K L (x^k) := by
  apply FaithfulSMul.algebraMap_injective K L
  rw [← psum_map,Arithmetic.Weil.orbit_map,psum_prod _ _ hk,trace_eq_sum_automorphisms]
  simp only [map_pow]

/-! ### Shifting one coefficient -/

theorem reverse_shift {P : K[X]} {N d : ℕ} (hP : P.natDegree = N) (hd : d ≤ N)
    (hN : (P + C c * X^(N-d)).natDegree = N) :
    (P + C c * X^(N-d)).reverse = P.reverse + C c * X^d := by
  rw [reverse,reverse,hN,hP,reflect_add,reflect_C_mul_X_pow,revAt_le (Nat.sub_le N d),
    Nat.sub_sub_self hd]

theorem logSeries_shift {R : K[X]} (hR : R.coeff 0 = 1) {d : ℕ} (hd : 1 ≤ d) (c : K) :
    ∃ E : PowerSeries K, PowerSeries.constantCoeff E = -((d:K)*c) ∧
      logSeries (R + C c * X^d) = logSeries R + PowerSeries.X^d * E := by
  set Rc := R + C c * X^d with hRc
  have hc0 : Rc.coeff 0 = 1 := by
    rw [hRc,coeff_add,coeff_C_mul_X_pow,ite_eq_right (by omega),add_zero,hR]
  have hr : (R : PowerSeries K) * (R : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_coe,hR]; exact one_ne_zero)
  have hrc : (Rc : PowerSeries K) * (Rc : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_coe,hc0]; exact one_ne_zero)
  set S := logSeries R with hS
  refine ⟨(PowerSeries.C (-((d:K)*c)) - PowerSeries.C c * S) * (Rc : PowerSeries K)⁻¹,?_,?_⟩
  · rw [map_mul,map_sub,map_mul,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_C,hS,
      constantCoeff_logSeries,PowerSeries.constantCoeff_inv,constantCoeff_coe,hc0]
    simp
  have hder : (X * derivative Rc : K[X]) = X * derivative R + C ((d:K)*c) * X^d := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le' hd
    rw [hRc,derivative_add,derivative_C_mul_X_pow]
    simp only [Nat.add_sub_cancel,C_mul,Nat.cast_add,Nat.cast_one]
    ring
  have hSR : S * (R : PowerSeries K) = ((-(X * derivative R) : K[X]) : PowerSeries K) := by
    rw [hS,logSeries,mul_assoc,mul_comm _ (R : PowerSeries K),hr,mul_one]
  have hL : logSeries Rc =
      ((-(X * derivative Rc) : K[X]) : PowerSeries K) * (Rc : PowerSeries K)⁻¹ := rfl
  have hRc' : (Rc : PowerSeries K) = (R : PowerSeries K) + PowerSeries.C c * PowerSeries.X^d := by
    rw [hRc,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]
  rw [hL,hder,hRc']
  rw [hRc'] at hrc
  simp only [Polynomial.coe_neg,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_pow,map_neg] at hSR ⊢
  linear_combination (-((R:PowerSeries K) + PowerSeries.C c * PowerSeries.X^d)⁻¹) * hSR + S * hrc

end Leak.Weil
