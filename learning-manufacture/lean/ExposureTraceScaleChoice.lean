module

public import ExposureTraceTolerance

/-! Selecting an integer moment order. The estimate for the
ratio n/k only improves if its dyadic lower bound is increased. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {k n b h d : ℕ}

theorem ratio_growth (hh : 10 ≤ h) (hd : h ≤ d) (hb : (h+4)*k ≤ b*2^(h-3)) :
    (d+4)*k ≤ b*2^(d-3) := by
  induction d, hd using Nat.le_induction with
  | base => exact hb
  | succ i hi ih =>
    rw [show i+1-3 = (i-3)+1 by omega,pow_succ,← mul_assoc]
    nlinarith

theorem exponent_room (hk : 80 ≤ k.sqrt) :
    12*k^2 ≤ 2^k.sqrt ∧ 2*(k+2) ≤ 2^k := by
  have ht := Nat.lt_succ_sqrt k
  have hl := Nat.sqrt_le_self k
  have hu : 3+4*(k+2)^3 ≤ 2^k.sqrt := by
    exact_mod_cast overhead (k := k) hk (by nlinarith)
  constructor
  · nlinarith [Nat.zero_le (k^3)]
  exact le_trans (by nlinarith [Nat.zero_le (k^3)] : 2*(k+2) ≤ 2^k.sqrt)
    (Nat.pow_le_pow_right (by decide) hl)

theorem moment_choice (hk : 4 ≤ k) (hm : Nat.log 2 n/2 < k)
    (hh : 10 ≤ h) (hn : 2^h*k ≤ n) (hb : 3 ≤ b) (hu : (h+4)*k ≤ b*2^(h-3)) :
    ∃ d t : ℕ, n ≤ k*2^d ∧ 0 < t ∧ t ≤ k^2 ∧ 8*(k*t) ≤ n ∧ (d+2)*k+k ≤ b*t := by
  let d := Nat.log 2 (n/k)
  have hlo : 2^h ≤ n/k := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  have hd : h ≤ d := Nat.le_log_of_pow_le (by decide) hlo
  have hd' : d ≤ Nat.log 2 n := Nat.log_mono_right (Nat.div_le_self _ _)
  have hp : 2^d*k ≤ n :=
    (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp
      (Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) hlo)))
  refine ⟨d+1,min (k^2) (2^(d-3)),?_,by positivity,min_le_left _ _,?_,?_⟩
  · rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/k))).le
  · refine (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left k (min_le_right _ _))).trans ?_
    rw [mul_left_comm,mul_comm k,show (8:ℕ) = 2^3 by decide,← pow_add,
      Nat.add_sub_of_le (by omega)]
    exact hp
  rw [mul_min,le_min_iff]
  constructor
  · have hs : d+4 ≤ 3*k := by omega
    nlinarith only [Nat.mul_le_mul_right k hs,Nat.mul_le_mul_right (k^2) hb]
  linarith only [ratio_growth hh hd hu]

end Exposure.TraceBounds
