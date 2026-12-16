module

public import ArithLayerBlockInput

/-! Choose a low block that fits twice in the public interval,
while retaining enough dimensions for the same logarithmic order. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered
variable {n p S : ℕ}

theorem scale (hp : 2^n < p) (hp' : p < 2^(n+1)) (hS : 0 < S)
    (hk : 130 ≤ multiplier n S) :
    ∃ d : ℕ, 0 < 64*d ∧ 64*d+1 ≤ n ∧ 2^(64*d) < p ∧ p ≤ 2^(65*d) ∧
      129 ≤ multiplier (64*d) S ∧
      n*Nat.log 2 (n/S) ≤ 4*((64*d)*Nat.log 2 (64*d/S)) := by
  let k := multiplier n S - 1
  let d := n/65+1
  have he : 129 ≤ k := by unfold k; omega
  have hs : 2*(2^(70*k)*S) ≤ n := by
    refine le_trans ?_ (multiplier_scale (by omega) hS)
    rw [← mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  have hl := Nat.le_mul_of_pos_right (2^(70*k)) hS
  have hn := Nat.lt_two_pow_self (n := 70*k)
  have hlo : n ≤ 2*(64*d) := by unfold d; omega
  have hhi : 64*d+1 ≤ n := by unfold d; omega
  have hq : 2^(64*d) < p := (Nat.pow_le_pow_right (by decide) (by omega : 64*d ≤ n)).trans_lt hp
  have hupp : p ≤ 2^(65*d) :=
    hp'.le.trans (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  have hu := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.le_div_iff_mul_le hS).mpr (by omega : 2^(70*k)*S ≤ 64*d))
  refine ⟨d,by omega,hhi,hq,hupp,by unfold multiplier; omega,?_⟩
  have hw : Nat.log 2 (n/S) ≤ 2*Nat.log 2 (64*d/S) := by
    unfold k multiplier at hu
    unfold multiplier at hk
    omega
  exact (Nat.mul_le_mul hlo hw).trans_eq (by ring)

end Layered

end Arithmetic
