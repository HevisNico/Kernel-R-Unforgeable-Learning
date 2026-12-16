module

public import ArithPowerTime

/-! Convert the explicit correlation error to a finite lower bound in
n log₂(n/S) for any prescribed positive advantage. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {n k b S T : ℕ} {ε : ℝ}

theorem square_le_power (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ 2 k]
    nlinarith

theorem error_rate (hk : 4 ≤ k) (hb : k ≤ b) : error k b ≤ 17/k := by
  have hp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have he : (k:ℝ)^2 ≤ 2^k := by exact_mod_cast square_le_power hk
  have hu : (k:ℝ) ≤ 2^k := by nlinarith [show (4:ℝ) ≤ k by exact_mod_cast hk]
  have hd : (k:ℝ) / 8 ≤ exponent k := by
    rw [exponent,two_mul,pow_add]
    field_simp
    nlinarith only [mul_le_mul he hu hp.le (by positivity)]
  have hs : (k:ℝ) ≤ Real.sqrt ((2:ℝ)^b) :=
    Real.le_sqrt_of_sq_le (he.trans (pow_le_pow_right₀ (by norm_num) hb))
  have hl := hd.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [error,Real.exp_neg,show (17:ℝ) = 2*8+1 by norm_num,add_div]
  refine add_le_add ?_ (one_div_le_one_div_of_le hp hs)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [one_div,inv_div] using one_div_le_one_div_of_le (by positivity) hl

def multiplier (n S : ℕ) := Nat.log 2 (n/S)/70

theorem multiplier_scale (hk : 129 ≤ multiplier n S) (hS : 0 < S) :
    2^(70*multiplier n S)*S ≤ n := by
  have hn : n/S ≠ 0 := by
    intro he
    simp [multiplier,he] at hk
  rw [← Nat.le_div_iff_mul_le hS]
  exact (Nat.pow_le_pow_right (by decide)
    (show 70*multiplier n S ≤ Nat.log 2 (n/S) by unfold multiplier; omega)).trans
      (Nat.pow_log_le_self _ hn)

theorem time_lower (hk : 129 ≤ multiplier n S) (hS : 0 < S)
    (ha : 17/(multiplier n S:ℝ) < ε)
    (hc : ∀ k b : ℕ, 129 ≤ k → 2^(70*k)*S ≤ n → T ≤ k*n → b = n/2^shiftBits k →
      ε ≤ error k b) :
    multiplier n S*n < T ∧ n * Nat.log 2 (n/S) < 140*T := by
  let k := multiplier n S
  let b := n/2^shiftBits k
  have hn := multiplier_scale hk hS
  have hb : k ≤ b := by
    have hh := (program_scale hk hS hn rfl (rfl : b = n/2^shiftBits k)).2.2
    have hl := Nat.le_mul_of_pos_left (2^(4*k)) hS
    have he := Nat.lt_two_pow_self (n := 4*k)
    change 2*(S*2^(4*k)) ≤ b at hh
    omega
  have ht : k*n < T := by
    by_contra! h
    exact ha.not_ge ((hc k b hk hn h rfl).trans (error_rate (by omega) hb))
  refine ⟨ht,?_⟩
  have hd : Nat.log 2 (n/S) ≤ 140*k := by unfold k multiplier; unfold multiplier at hk; omega
  exact (Nat.mul_le_mul_left n hd).trans_lt (by
    rw [mul_comm n, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ht (by decide))

end Arithmetic
