module

public import ArithEpochClock
public import ArithEpochCount

/-! At the chosen multiplier, the remaining two powers of two per
multiplier unit absorb the constants and all epoch records. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {e n k S r b : ℕ}

theorem scale (he : 0 < e) (hs : 0 < S) (hk : k = parameter e n S) (hl : threshold e ≤ k)
    (hr : r = 2^(4*k)) (hb : b = n/2^shift (4*e) k) :
    4*r ≤ n ∧ k ≤ b ∧ 2*(5*(S*r)*e) ≤ b := by
  have hn := (bracket hs hk hl).1
  unfold threshold at hl
  have hu : 2*(5*(S*r)*e) ≤ b := by
    rw [hb,Nat.le_div_iff_mul_le (by positivity)]
    refine le_trans ?_ hn
    have hc : 10*e ≤ 2^(e+4) := by
      rw [pow_add]
      have := Nat.lt_two_pow_self (n := e)
      omega
    rw [show 2*(5*(S*r)*e)*2^shift (4*e) k = 10*e*r*2^shift (4*e) k*S by ring]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans ?_
    rw [hr,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [show slope e*k = 4*e*2^(4*e)*k + 6*k by unfold slope; ring,
      show shift (4*e) k = 4*e*2^(4*e)*k + shift (4*e) 0 by unfold shift; ring]
    omega
  have hh : b ≤ n := by rw [hb]; exact Nat.div_le_self _ _
  have := Nat.le_mul_of_pos_left r hs
  have := Nat.le_mul_of_pos_right (5*(S*r)) he
  have := Nat.lt_two_pow_self (n := 4*k)
  exact ⟨by omega,by omega,hu⟩

end Epochs

end Arithmetic
