module

public import ArithEpochScale

/-! Bracket the input length at the multiplier from the paper.
The upper bracket gives a bound for one recorded duration. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {e n k S T r : ℕ}

def slope (e : ℕ) := 4*e*2^(4*e)+6
def parameter (e n S : ℕ) := Nat.log 2 (n/S)/slope e
def threshold (e : ℕ) := shift (4*e) 0 + slope e + e + 8

theorem bracket (hs : 0 < S) (hk : k = parameter e n S) (hl : threshold e ≤ k) :
    2^(slope e*k)*S ≤ n ∧ n < 2^(slope e*(k+1))*S := by
  have hc : 0 < slope e := by unfold slope; omega
  have hu : Nat.log 2 (n/S) < slope e*(k+1) := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul hc]
    exact hk.symm.le.trans_lt (Nat.lt_succ_self _)
  have hn : n/S ≠ 0 := by
    intro h
    simp [parameter,h] at hk
    unfold threshold at hl
    omega
  refine ⟨?_,(Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_pow_of_log_lt (by decide) hu)⟩
  rw [← Nat.le_div_iff_mul_le hs]
  apply Nat.pow_le_of_le_log hn
  rw [hk,parameter,mul_comm]
  exact Nat.div_mul_le_self _ _

theorem clock (hs : 0 < S) (hk : k = parameter e n S) (hl : threshold e ≤ k)
    (hr : r = 2^(4*k)) (ht : T ≤ k*n) : T+1 ≤ 2^(2*(S*r)) := by
  obtain ⟨hn,hu⟩ := bracket hs hk hl
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hh : k+slope e*(k+1) ≤ r := by
    unfold threshold at hl
    refine le_trans ?_ ((square_le_power (by omega : 4 ≤ k+1)).trans ?_)
    · have h := Nat.mul_le_mul_right (k+1) (show slope e ≤ k by omega)
      nlinarith
    rw [hr]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : T < 2^k*n := ht.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self hp)
  refine he.trans_le ((Nat.mul_le_mul_left _ (hu.le.trans
    (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := S)).le))).trans ?_)
  rw [← pow_add,← pow_add,← add_assoc]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.le_mul_of_pos_left r hs
  have := Nat.le_mul_of_pos_right S (show 0 < r by rw [hr]; positivity)
  omega

end Epochs

end Arithmetic
