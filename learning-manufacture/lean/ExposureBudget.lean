module

public import ExposureConstruction
public import Mathlib.Data.Nat.Choose.Bounds

/-! Absorb the number of face directions and leaf tests in a uniform
finite concentration budget. The cost of the labels is kept below one nat per bit. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {k e n q z : ℕ}

theorem two_le_exp : 2 ≤ Real.exp (3/4) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8+1)
    (Real.add_one_le_exp (1/8)) 6
  rw [← Real.exp_nat_mul,show ((6:ℕ):ℝ)*(1/8) = 3/4 by norm_num] at h
  exact le_trans (by norm_num) h

private theorem scale_aux (hk : (2:ℝ) ≤ k) :
    (2*(k+e:ℝ)+2)*(k+e) + 2*(k+e) + 1 ≤ (2:ℝ)^e * ((k+2:ℝ)^3-(k+1)) := by
  induction e with
  | zero =>
    push_cast
    rw [pow_zero]
    nlinarith [show 0 ≤ (k:ℝ)^3 by positivity]
  | succ e ih =>
    rw [Nat.cast_succ,pow_succ]
    have h : (2:ℝ) ≤ k+e := hk.trans (le_add_of_nonneg_right (by positivity))
    nlinarith [mul_self_le_mul_self (by norm_num) h]

theorem face_cost (hk : 2 ≤ k) (hn : n ≤ 2^(2*(k+e)+2))
    (hq : q ≤ 2^(k+e)) :
    (2:ℝ)^(k+e) * q * n.choose (k+e) * 2 ≤
      Real.exp (2^e * ((k+2:ℝ)^3-(k+1))) := by
  let K := k+e
  let b := (2*K+2)*K + 2*K + 1
  have hc : 2^K*q*n.choose K*2 ≤ 2^b := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq)
      ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn K)))) ?_
    unfold b
    rw [pow_succ 2 ((2*K+2)*K+2*K),pow_add 2 ((2*K+2)*K),pow_mul 2 (2*K+2),
      show (2:ℕ)^(2*K) = 2^K*2^K by rw [two_mul,pow_add]]
    exact le_of_eq (by rw [mul_comm (2^K*2^K)])
  have hb : (b:ℝ) ≤ 2^e * ((k+2:ℝ)^3-(k+1)) := by
    unfold b K
    push_cast
    exact scale_aux (by exact_mod_cast hk)
  calc
    _ ≤ (2:ℝ)^b := by exact_mod_cast hc
    _ ≤ Real.exp b := by
      have hh := pow_le_pow_left₀ (by norm_num) two_le_exp b
      rw [← Real.exp_nat_mul] at hh
      exact hh.trans (Real.exp_le_exp.mpr (by linarith [(Nat.cast_nonneg (α := ℝ) b)]))
    _ ≤ _ := Real.exp_le_exp.mpr hb

theorem small_risk {ν t a : ℝ} (hk : 2 ≤ k) (hn : n ≤ 2^(2*(k+e)+2))
    (hq : q ≤ 2^(k+e)) (hs : 3/4*(z:ℝ)+(k+2:ℝ)^3 ≤ 2^k*(t*a-ν*t^2)) :
    (q:ℝ)*n.choose (k+e)*risk (2^e) (2^(k+e)) k (2^z) ν t a ≤ 1/2^(k+e) := by
  have ht : (2:ℝ)^z*(k+2:ℝ) ≤ Real.exp (3/4*z+(k+1:ℝ)) := by
    rw [Real.exp_add,mul_comm (3/4),Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) two_le_exp _)
      (by linarith [Real.add_one_le_exp (k+1:ℝ)]) (by positivity) (by positivity)
  have he := pow_le_pow_left₀ (by positivity) ht (2^e)
  rw [← Real.exp_nat_mul] at he
  push_cast at he
  rw [le_div_iff₀ (by positivity)]
  unfold risk
  push_cast
  let R := Real.exp ((2:ℝ)^(k+e)*(ν*t^2-t*a))
  calc
    _ = ((2:ℝ)^(k+e)*q*n.choose (k+e)*2) *
          ((2:ℝ)^z*(k+2:ℝ))^(2^e) * R := by unfold R; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (face_cost hk hn hq) he (by positivity) (by positivity))
      (Real.exp_pos _).le
    _ ≤ 1 := by
      unfold R
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff,pow_add]
      linarith only [mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ 2^e by positivity)]

end Exposure
