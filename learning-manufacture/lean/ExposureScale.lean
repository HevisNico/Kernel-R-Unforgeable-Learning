module

public import ExposureConverse

/-! Integer thresholds for the double logarithm. All logarithms in the
length statement are rounded down, including the inner logarithm. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

def loss (k : ℕ) := Nat.log 2 (Nat.log 2 k)

variable {k C r h : ℕ} {ε : ℝ}

private theorem twice_log (n : ℕ) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

theorem loss_small (hk : 2 ≤ k) : 2 * loss k ≤ k := by
  unfold loss
  have h := Nat.log_le_self 2 (Nat.log 2 k)
  exact (Nat.mul_le_mul_left 2 h).trans ((twice_log _).trans (Nat.pow_log_le_self _ (by omega)))

theorem log_cost (hk : 2 ≤ k) :
    Real.log (2*(k+2:ℝ)) ≤ 4 * (2:ℝ)^loss k := by
  let l := Nat.log 2 k
  have hk' : 2*(k+2) ≤ 2^(l+3) := by
    have h : k < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) k
    rw [show l+3 = (l+1)+2 by omega,pow_add]
    omega
  have hl : l+3 ≤ 4*2^loss k := by
    have ha : l < 2^(loss k+1) := Nat.lt_pow_succ_log_self (by decide) l
    have hb : 0 < 2^loss k := by positivity
    rw [pow_succ] at ha
    omega
  calc
    _ ≤ Real.log (2^(l+3):ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hk')
    _ = ((l+3:ℕ):ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ ((l+3:ℕ):ℝ) := mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
    _ ≤ _ := by exact_mod_cast hl

theorem sufficient (hk : 2 ≤ k) (hc : 32 < 2^C * ε^2)
    (hr : r + loss k + C ≤ k) :
    8 * (2:ℝ)^r * Real.log (2*(k+2:ℝ)) < 2^k * ε^2 := by
  calc
    _ ≤ 8 * 2^r * (4 * (2:ℝ)^loss k) :=
      mul_le_mul_of_nonneg_left (log_cost hk) (by positivity)
    _ = (2:ℝ)^(r+loss k) * 32 := by rw [pow_add]; ring
    _ < (2:ℝ)^(r+loss k) * (2^C * ε^2) := mul_lt_mul_of_pos_left hc (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (sq_nonneg _)

theorem column_parameters (hk : 2 ≤ k) (hl : 2*h ≤ Nat.log 2 k) :
    ∃ a : ℕ, (h-1)*2^a < k+h ∧ 2^loss k ≤ 2*(a+1) := by
  let l := Nat.log 2 k
  have h₀ : l ≠ 0 := (Nat.log_pos (by decide : 1 < 2) hk).ne'
  change 2*h ≤ l at hl
  refine ⟨l-h,?_,?_⟩
  · have he : h-1 < 2^h := lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_two_pow_self
    calc
      _ < 2^h * 2^(l-h) := Nat.mul_lt_mul_of_pos_right he (by positivity)
      _ = 2^l := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
      _ ≤ k := Nat.pow_log_le_self _ (by omega)
      _ ≤ _ := by omega
  exact (Nat.pow_log_le_self 2 h₀).trans (by omega)

theorem budget_small {a : ℕ} (ha : 2^loss k ≤ 2*(a+1)) (hr : k+C ≤ r+loss k) :
    budget k h a (2^r) ≤ 2 / (2:ℝ)^h + 2*2^h / 2^C := by
  unfold budget
  apply add_le_add_right
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (2:ℝ)^(k+C) ≤ 2^(r+loss k) := pow_le_pow_right₀ (by norm_num) hr
  have hh : (2:ℝ)^loss k ≤ 2*(a+1:ℝ) := by exact_mod_cast ha
  calc
    _ = (2:ℝ)^(k+C)*2^h := by rw [pow_add,pow_add]; ring
    _ ≤ (2:ℝ)^(r+loss k)*2^h := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by
      rw [pow_add]
      convert mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^r * 2^h by positivity) using 1 <;> ring

end Exposure
