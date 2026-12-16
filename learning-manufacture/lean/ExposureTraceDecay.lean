module

public import ExposureTraceTable

/-! The moment and full-table exponent budgets absorb the larger
constant in the unconditional parity bound. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {n a b m t : ℕ}

theorem linear_room (hn : 80 ≤ n) : 384*n ≤ 2^(n/4) := by
  have hi (j : ℕ) (hj : 20 ≤ j) : 384*(4*j+3) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  exact le_trans (Nat.mul_le_mul_left 384 (show n ≤ 4*(n/4)+3 by omega)) (hi _ (by omega))

theorem moment_error (hn : 80 ≤ n) (ht : t ≤ n) (hc : 4*(a*t) ≤ n) :
    ((2:ℝ)^a)^t * beta (2^n) (64*(2*t)) ≤ 1 := by
  rw [← pow_mul]
  exact beta_bound (b := n/4) ((show 3*(64*(2*t)) ≤ 384*n by omega).trans (linear_room hn))
    (by omega)

theorem table_error {K r : ℕ} (hm : 2*(a+r*2^K+(K+8)) ≤ n) :
    (2:ℝ)^a * delta (2^n) (2^r) (2^K) ≤ 1 := by
  let β := beta (2^n) (64*2^K)
  have hp : 0 ≤ β := beta_pos (by positivity) (by positivity)
  have hb : 3*(64*2^K) ≤ (2:ℕ)^(K+8) := by rw [pow_add,mul_comm _ (2^8)]; omega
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

end Exposure.TraceBounds
