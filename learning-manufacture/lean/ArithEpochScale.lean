module

public import ArithEpochPairs

/-! Use the panel size from equation (4) with d directions.
The gap absorbs both the power-phase radical and the pole count. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {d n k b m : ℕ}

def shift (d k : ℕ) := (d*(k+3)+4)*2^d
def price (d k : ℕ) := (d*(k+3)+1)*2^d
def margin (d k : ℕ) := price d k + 2*d + 1

theorem gaps (hd : 0 < d) :
    k+2 ≤ shift d k ∧ margin d k + d + 2 ≤ shift d k := by
  have he := Nat.lt_two_pow_self (n := d)
  have hl := Nat.le_mul_of_pos_left (k+3) hd
  have hp := Nat.le_mul_of_pos_right (d*(k+3)+4) (Nat.two_pow_pos d)
  unfold shift margin price
  refine ⟨by omega,?_⟩
  rw [add_mul,add_mul (d*(k+3)) 4]
  omega

theorem lengths (hd : 0 < d) (hb : 0 < b) (hs : 2^shift d k*b ≤ n)
    (hm : m = n/2^(k+1)) :
    b ≤ m ∧ m ≤ n ∧ n ≤ 2^(k+3)*(m+1-b) ∧
    2^margin d k*b ≤ n+1-b ∧ 2*(margin d k*b+(d+2)) ≤ n := by
  obtain ⟨hl,hu⟩ := gaps (k := k) hd
  have he : 2^(k+1)*(2*b) ≤ n := by
    rw [← mul_assoc,← pow_succ]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl)).trans hs
  have hp : 2*b ≤ m := by rw [hm,Nat.le_div_iff_mul_le (by positivity),mul_comm]; exact he
  refine ⟨by omega,hm.symm ▸ Nat.div_le_self _ _,?_,?_,?_⟩
  · have hh : n < (m+1)*2^(k+1) := by
      rw [hm,add_mul,one_mul]; exact Nat.lt_div_mul_add (by positivity)
    rw [show k+3 = (k+1)+2 by omega,pow_add,mul_assoc]
    exact hh.le.trans (by rw [mul_comm (m+1)]; exact Nat.mul_le_mul_left _ (by omega))
  · have hh := (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : margin d k + 1 ≤ shift d k))).trans hs
    rw [pow_succ,mul_right_comm] at hh
    have := Nat.le_mul_of_pos_left b (Nat.two_pow_pos (margin d k))
    omega
  have ha : margin d k + d + 2 ≤ 2^(shift d k - 1) := by
    have := Nat.lt_two_pow_self (n := shift d k - 1)
    omega
  have hh := Nat.mul_le_mul_right b ha
  have := Nat.le_mul_of_pos_right (d+2) hb
  rw [show shift d k = shift d k - 1 + 1 by omega,pow_succ,mul_right_comm] at hs
  rw [add_assoc,add_mul] at hh
  omega

end Epochs

end Arithmetic
