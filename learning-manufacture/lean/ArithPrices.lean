module

public import ArithTime
public import TimeBox

/-! Dyadic estimates for both binomial factors in the four-direction
bound. All rounding is carried out in the natural numbers. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {n k b m : ℕ}

def shiftBits (k : ℕ) := 64*k+256
def saving (k b : ℕ) := (64*k+224)*b

theorem lengths (hb : 0 < b) (hs : 2^shiftBits k*b ≤ n) (hm : m = n/2^(k+1)) :
    2*b ≤ m ∧ m ≤ n ∧ n ≤ 2^(k+3)*(m+1-b) ∧
    2^(64*k+255)*b ≤ n+1-b ∧ 2*(saving k b+6) ≤ n := by
  have he : 2^(k+1)*(2*b) ≤ n := by
    rw [← mul_assoc,← pow_succ]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by unfold shiftBits; omega))).trans hs
  have hp : 2*b ≤ m := by rw [hm,Nat.le_div_iff_mul_le (by positivity),mul_comm]; exact he
  refine ⟨hp,hm.symm ▸ Nat.div_le_self _ _,?_,?_,?_⟩
  · have hh : n < (m+1)*2^(k+1) := by
      rw [hm,add_mul,one_mul]; exact Nat.lt_div_mul_add (by positivity)
    rw [show k+3 = (k+1)+2 by omega,pow_add,mul_assoc]
    exact hh.le.trans (by rw [mul_comm (m+1)]; exact Nat.mul_le_mul_left _ (by omega))
  · unfold shiftBits at hs
    rw [pow_succ, mul_right_comm] at hs
    have hh := Nat.mul_le_mul_right b (show 1 ≤ 2^(64*k+255) from Nat.two_pow_pos _)
    omega
  have hu : 64*k+230 ≤ 2^(64*k+255) :=
    (show 64*k+230 ≤ 64*k+255 by omega).trans (Nat.lt_two_pow_self (n := 64*k+255)).le
  unfold shiftBits at hs
  rw [pow_succ,mul_right_comm] at hs
  unfold saving
  have hv := Nat.mul_le_mul_right b hu
  rw [add_mul] at hv ⊢
  omega

theorem price_lower (hb : b ≤ m) (hm : m ≤ n) (hr : n ≤ 2^(k+3)*(m+1-b)) :
    1/(2:ℝ)^((k+3)*b) ≤ ratio n m b := by
  have hp : 0 < (n.choose b:ℝ) := by exact_mod_cast Nat.choose_pos (hb.trans hm)
  rw [ratio,div_le_div_iff₀ (by positivity) hp,one_mul,pow_mul,mul_comm]
  exact_mod_cast ratio_choose _ hr

theorem panel_count (hh : 2^(64*k+255)*b ≤ n+1-b) :
    (2:ℝ)^(saving k b) ≤ n.choose b := by
  have hu : 2^saving k b ≤ n.choose b := by
    rw [saving,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64*k+224 ≤ 64*k+255 by omega)) _).trans (many _ hh)
  exact_mod_cast hu

end Arithmetic
