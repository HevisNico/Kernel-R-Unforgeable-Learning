module

public import ExposureTraceRates
public import ExposureTolerance

/-! At the logarithmic stopping scale the table error covers
both the choice of direction and the union over all candidates. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {K n k r : ℕ}

def slack (K : ℕ) := (2*K+2)*K + 2*K

theorem log_scale (hK : K = Nat.log 2 n/2) (hk : 10 ≤ K) (hr : r ≤ K) :
    K ≤ n ∧ n ≤ 2^(2*K+2) ∧ 2*(slack K+r*2^K+(K+8)) ≤ n ∧
    2^r*(n.choose K:ℝ)/2^slack K ≤ 1/2^K := by
  have hn := Nat.log_le_self 2 n
  have hl : 2^(2*K) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by omega : 2*K ≤ Nat.log 2 n)).trans
      (Nat.pow_log_le_self _ (by omega))
  have hu : n ≤ 2^(2*K+2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨by omega,hu,?_,?_⟩
  · have hs : slack K+(K+8) ≤ 2*(K*(2*K+2)) := by unfold slack; nlinarith
    have hm : 8 ≤ (2:ℕ)^K := (by decide : 8 ≤ (2:ℕ)^3).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have ht : 4*r ≤ K*(2*K+2) := by nlinarith
    refine le_trans ?_ ((room_at_scale hk).trans hl)
    nlinarith only [hs,Nat.mul_le_mul_right (2^K) ht,
      Nat.mul_le_mul_left (K*(2*K+2)) hm]
  have he : n.choose K ≤ 2^((2*K+2)*K) :=
    (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hu K).trans (by rw [pow_mul]))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hw : (n.choose K:ℝ) ≤ 2^((2*K+2)*K) := by exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ (2:ℝ)^r)) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold slack; omega)

end Exposure.TraceBounds
