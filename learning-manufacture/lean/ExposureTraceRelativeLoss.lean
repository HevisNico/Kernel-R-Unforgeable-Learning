module

public import ExposureTraceCandidate

/-! An explicit scale for relative loss. It exceeds each fixed
integer once both k and n/k are sufficiently large. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {k n u : ℕ}

def scale (n k : ℕ) := min (k.sqrt/8) (Nat.log 2 (n/k)/80)

def length (n k : ℕ) := k - (k/scale n k + 3 + 2*k.sqrt)

theorem scale_ge (hu : 8*u ≤ k.sqrt) (hk : 0 < k) (hn : 2^(80*u)*k ≤ n) :
    u ≤ scale n k := by
  have ha := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.le_div_iff_mul_le hk).mpr hn)
  unfold scale
  omega

theorem relative_loss (hu : u = scale n k) (hk : 80 ≤ k.sqrt) (hl : 4 ≤ u) :
    u * (k-length n k) ≤ 2*k ∧ length n k + (k/u+3) + k.sqrt + 2*(k.sqrt/2) ≤ k := by
  have hm : 8*u ≤ k.sqrt := by unfold scale at hu; omega
  have h₁ : u*(3+2*k.sqrt) ≤ k := by nlinarith [Nat.sqrt_le k]
  have h₂ : u*(k/u+3+2*k.sqrt) ≤ 2*k := by
    rw [add_assoc,mul_add]
    exact (Nat.add_le_add (Nat.mul_div_le k u) h₁).trans (by omega)
  have h₃ := (Nat.mul_le_mul_right (k/u+3+2*k.sqrt) hl).trans h₂
  unfold length
  rw [← hu,Nat.sub_sub_self (by omega : k/u+3+2*k.sqrt ≤ k)]
  exact ⟨h₂,by omega⟩

theorem ratio_slack (hu : 4 ≤ u) :
    (80*u+4)*k ≤ (k/u+3)*2^(80*u-3) := by
  have hp := linear_room (by omega : 80 ≤ 80*u)
  have he : (80*u+4)*u ≤ 2^(80*u-3) := by
    refine (Nat.mul_le_mul (by omega : 80*u+4 ≤ 2^(80*u/4))
      (by omega : u ≤ 2^(80*u/4))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₀ : k ≤ (k/u+3)*u := by
    have hh := Nat.mod_add_div k u
    have hl := Nat.mod_lt k (by omega : 0 < u)
    nlinarith
  refine (Nat.mul_le_mul_left (80*u+4) h₀).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ he

end Exposure.TraceBounds
