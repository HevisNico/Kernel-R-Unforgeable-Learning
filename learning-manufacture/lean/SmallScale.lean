module

public import SmallWitness

/-! Dyadic panel and sample sizes for a prescribed exponent a. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

def depth (k l : ℕ) := k + 7*l
def shift (k l : ℕ) := 8*depth k l + l + 24
def panel (k l n : ℕ) := n / 2^(shift k l)
def sampleSize (k l a : ℕ) := 2^(depth k l+4)*a
def unread (k l b : ℕ) := 2^(7*depth k l+l+25)*b

structure Regime (k l n a S : ℕ) : Prop where
  large : 16 ≤ k
  scale : 5 ≤ l
  lower : l ≤ k
  upper : k ≤ 2^l
  exponent : k^8 ≤ a
  space : 2^(shift k l + 8*l + 4)*S ≤ n
  length : 2^(shift k l + depth k l + 8*l + 8)*a ≤ n

namespace Regime
variable {k l n a S : ℕ} (u : Regime k l n a S)
include u

theorem positive : 0 < a := lt_of_lt_of_le (by have := u.large; positivity) u.exponent

omit u in
theorem low : 2^(shift k l)*panel k l n ≤ n := Nat.mul_div_le _ _

theorem room : 2^(depth k l+8*l+8)*a ≤ panel k l n := by
  rw [panel,Nat.le_div_iff_mul_le (by positivity),mul_comm,← mul_assoc,← pow_add]
  exact le_trans (le_of_eq (by ring_nf)) u.length

theorem reserve : 256*a ≤ panel k l n := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) u.room
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ depth k l+8*l+8)

theorem pos : 0 < panel k l n := by have := u.reserve; have := u.positive; omega

theorem high : n ≤ 2^(shift k l+1)*panel k l n := by
  have v := Nat.lt_mul_of_div_lt (show n / 2^(shift k l) < panel k l n + 1 from Nat.lt_succ_self _)
    (by positivity)
  rw [mul_comm] at v
  rw [pow_succ,mul_assoc]
  exact v.le.trans (Nat.mul_le_mul_left _ (by have := u.pos; omega))

theorem count :
    (S+2*sampleSize k l a)*k^8 + (a+2) ≤ panel k l n := by
  have r : k^8 ≤ 2^(8*l) := by
    rw [mul_comm 8 l,pow_mul]
    exact Nat.pow_le_pow_left u.upper _
  have s : 16*(S*k^8) ≤ panel k l n := by
    rw [panel,Nat.le_div_iff_mul_le (by positivity)]
    refine le_trans ?_ u.space
    rw [pow_add,pow_add]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left S r))) ?_
    exact le_of_eq (by ring)
  have h : 4*(2*sampleSize k l a*k^8) ≤ panel k l n := by
    refine le_trans ?_ u.room
    refine le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ r)) ?_
    rw [sampleSize,pow_add,pow_add,pow_add]
    exact le_trans (le_of_eq (by ring : 4*(2*(2^(depth k l)*2^4*a)*2^(8*l)) =
      2^(depth k l)*2^(8*l)*128*a)) (by gcongr; norm_num)
  rw [add_mul]
  have := u.positive
  have := u.reserve
  omega

theorem bounds :
    2*panel k l n ≤ unread k l (panel k l n) ∧ unread k l (panel k l n) ≤ n ∧
    n ≤ 2^(depth k l)*unread k l (panel k l n) ∧
    2^(depth k l)*unread k l (panel k l n) ≤ 2*n := by
  have d : 1 ≤ depth k l := by unfold depth; have := u.large; omega
  unfold unread
  refine ⟨Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _),
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold shift; omega))).trans low,?_⟩
  rw [← mul_assoc,← pow_add,show depth k l+(7*depth k l+l+25) = shift k l+1 by unfold shift; omega]
  exact ⟨u.high,by rw [pow_succ',mul_assoc]; exact Nat.mul_le_mul_left _ low⟩

end Regime

end ProbeBounds.Time.Small
