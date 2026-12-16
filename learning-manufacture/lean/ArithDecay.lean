module

public import ExposureRoot

/-! Exponential estimates for the restored parity bound, uniform over the
moment order and coefficients. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {n a b m t : ℕ}

theorem beta_pos (hn : 0 < n) (hm : 0 < m) : 0 ≤ beta n m := by
  have he : (1:ℝ) ≤ m := by exact_mod_cast hm
  have : 0 ≤ 2*(m:ℝ)-1 := by linarith
  unfold beta
  positivity

theorem beta_bound (hm : 3*m ≤ 2^b) (hn : 2*(a+b) ≤ n) :
    (2:ℝ)^a * beta (2^n) m ≤ 1 := by
  let Q := (2:ℝ)^n
  have hq : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ Real.sqrt Q := Real.one_le_sqrt.mpr hq
  have he : (2:ℝ)^(a+b) ≤ Real.sqrt Q := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul,mul_comm (a+b)]
    exact pow_le_pow_right₀ (by norm_num) hn
  have hh : 3*(m:ℝ) ≤ 2^b := by exact_mod_cast hm
  have hp : (2*(m:ℝ)-1)*Real.sqrt Q + m ≤ (2:ℝ)^b * Real.sqrt Q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
    nlinarith [(Nat.cast_nonneg (α := ℝ) m)]
  rw [beta,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,div_le_one (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2:ℝ)^a)).trans
    (by rw [← mul_assoc,← pow_add]; exact (mul_le_mul_of_nonneg_right he
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by unfold Q; positivity)))

theorem linear_room (hn : 80 ≤ n) : 96*n ≤ 2^(n/4) := by
  have hi (j : ℕ) (hj : 20 ≤ j) : 96*(4*j+3) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  exact le_trans (Nat.mul_le_mul_left 96 (show n ≤ 4*(n/4)+3 by omega)) (hi _ (by omega))

theorem moment_error (hn : 80 ≤ n) (ht : t ≤ n) (hc : 4*(a*t) ≤ n) :
    ((2:ℝ)^a)^t * beta (2^n) (2*t) ≤ 1 := by
  rw [← pow_mul]
  exact beta_bound (b := n/4) ((show 3*(2*t) ≤ 96*n by omega).trans (linear_room hn))
    (by omega)

theorem table_error {K r : ℕ} (hm : 2*(a+r*2^K+(K+2)) ≤ n) :
    (2:ℝ)^a * delta (2^n) (2^r) (2^K) ≤ 1 := by
  let β := beta (2^n) (2^K)
  have hp : 0 ≤ β := beta_pos (by positivity) (by positivity)
  have hb : 3*2^K ≤ (2:ℕ)^(K+2) := by rw [pow_add,mul_comm 3]; omega
  have hc := beta_bound hb hm
  rw [pow_add 2 a] at hc
  have hu : 1 ≤ (2:ℝ)^(r*2^K) := one_le_pow₀ (by norm_num)
  have he : Real.sqrt (((2:ℝ)^(r*2^K)-1)*β^2) ≤ (2:ℝ)^(r*2^K)*β := by
    rw [Real.sqrt_le_left (by positivity),mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [delta,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  rw [mul_assoc] at hc
  exact (mul_le_mul_of_nonneg_left
    ((div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans he)
    (by positivity : 0 ≤ (2:ℝ)^a)).trans hc

end Arithmetic
