module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! A complex polynomial with constant coefficient one factors
into normalized linear terms. Their number is its actual degree. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial

theorem linear_factors (P : ℂ[X]) (h : P.eval 0 = 1) :
    ∃ (I : Type) (_ : Fintype I) (a : I → ℂ),
      Fintype.card I = P.natDegree ∧ P = ∏ i, (1 - C (a i)*X) := by
  induction n : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hn : P.natDegree = 0
    · have he := eq_C_of_natDegree_eq_zero hn
      rw [coeff_zero_eq_eval_zero,h,map_one] at he
      exact ⟨Empty,inferInstance,Empty.elim,by simp [← n,hn],by simpa using he⟩
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (by
      intro hd
      exact hn (by rw [natDegree,hd]; rfl))
    have hx' : x ≠ 0 := by
      rintro rfl
      exact one_ne_zero (h.symm.trans hx)
    obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr hx
    let R := C (-x) * Q
    have he : P = (1 - C x⁻¹*X) * R := by
      rw [hq]
      unfold R
      rw [← mul_assoc,sub_mul 1,one_mul,mul_right_comm (C x⁻¹),← C_mul,
        mul_neg,inv_mul_cancel₀ hx',map_neg,map_neg,map_one]
      ring
    have hr := h
    rw [he] at hr
    simp only [eval_mul,eval_sub,eval_one,eval_X,mul_zero,sub_zero,one_mul] at hr
    have hQ : Q ≠ 0 := by intro hz; simp [R,hz] at hr
    have hh : R.natDegree + 1 = P.natDegree := by
      rw [hq,natDegree_mul (X_sub_C_ne_zero x) hQ,natDegree_X_sub_C]
      rw [show R = C (-x)*Q from rfl,natDegree_mul (C_ne_zero.mpr (neg_ne_zero.mpr hx')) hQ,natDegree_C]; omega
    obtain ⟨I,fi,a,ha,ha'⟩ := ih R.natDegree (by omega) R hr rfl
    refine ⟨Option I,inferInstance,fun i => i.elim x⁻¹ a,?_,?_⟩
    · rw [Fintype.card_option,ha]; omega
    rw [Fintype.prod_option]
    simpa only [Option.elim_none,Option.elim_some,← ha'] using he

end Arithmetic.Weil
