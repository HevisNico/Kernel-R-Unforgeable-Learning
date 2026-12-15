module

public import TimeBox

/-! A dyadic choice of the panel size, rank scale and block count. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open Binary Quartic
variable {n N c D S b C T : ℕ}

def blocks (D : ℕ) := 2^(4*D)
def panel (n D : ℕ) := n / 2^(48*D)
def free (b D : ℕ) := 2^(46*D)*b

structure Scale (n D S b : ℕ) : Prop where
  large : 8 ≤ D
  width : 1 ≤ S
  room : 2^(46*D)*S ≤ b
  low : 2^(48*D)*b ≤ n
  high : n ≤ 2^(49*D)*b

theorem choose_scale (hd : 8 ≤ D) (hs : 1 ≤ S) (len : 2^(96*D)*S ≤ N)
    (dn : N ≤ 2*n) : Scale n D S (panel n D) := by
  have room : 2^(46*D)*S ≤ panel n D := by
    rw [panel,Nat.le_div_iff_mul_le (by positivity)]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [mul_right_comm _ S,← pow_add,← mul_assoc,← pow_succ']
    exact (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by decide) (by omega))).trans
      (len.trans dn)
  have pos : 0 < panel n D := lt_of_lt_of_le (by positivity) room
  refine ⟨hd,hs,room,Nat.mul_div_le _ _,?_⟩
  have u := Nat.lt_mul_of_div_lt (show n / 2^(48*D) < panel n D + 1 from Nat.lt_succ_self _)
    (by positivity)
  rw [mul_comm] at u
  refine u.le.trans ((Nat.mul_le_mul_left _ (by omega : panel n D+1 ≤ 2*panel n D)).trans ?_)
  rw [← mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

namespace Scale
variable (s : Scale n D S b)
include s

theorem positive : 0 < b := lt_of_lt_of_le (Nat.mul_pos (by positivity) s.width) s.room

theorem reserve : 64*D ≤ b := by
  have h := s.large
  calc
    _ ≤ 2^6*2^D := Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le
    _ ≤ 2^(46*D) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ b := (Nat.le_mul_of_pos_right _ s.width).trans s.room

theorem free_bounds :
    2*b ≤ free b D ∧ free b D ≤ n ∧ n ≤ 2^(3*D)*free b D ∧
    2^(2*D)*free b D ≤ n := by
  have hd := s.large
  unfold free
  refine ⟨Nat.mul_le_mul_right b (Nat.le_self_pow (by omega) _),
    (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) (by omega))).trans s.low,?_,?_⟩
  · rw [← mul_assoc,← pow_add,show 3*D+46*D = 49*D by omega]
    exact s.high
  rw [← mul_assoc,← pow_add,show 2*D+46*D = 48*D by omega]
  exact s.low

theorem rank_size (den : denominator (3*c) ≤ D) :
    32*D*b ∈ admissible n (3*c) (Binary.scale n) := by
  have hd := s.large
  have hb := s.reserve
  have k : 256 * Binary.scale n ≤ 4 * (32*D*b) := by
    have lt : n < 2^(49*D+b) := by
      rw [pow_add]
      exact s.high.trans_lt (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity))
    have l : Binary.scale n ≤ 49*D+b := by
      have pn : 0 < n := lt_of_lt_of_le (by have := s.positive; positivity) s.low
      have q := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.pow_log_le_self 2 pn.ne').trans_lt lt)
      unfold Binary.scale
      omega
    have a := Nat.mul_le_mul_right b hd
    rw [mul_assoc 32]
    omega
  have upper : D*(4*(32*D*b)) ≤ n := by
    rw [show D*(4*(32*D*b)) = (2^7*D^2)*b by ring]
    refine (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (square_le_power
      (show 4 ≤ D by omega))).trans ?_)).trans s.low
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have u := (Nat.le_mul_of_pos_left _ (show 0 < D by omega)).trans upper
  have := s.positive
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have : 0 < 32*D*b := (by positivity); omega),
    k,(Nat.mul_le_mul_right _ den).trans upper⟩

theorem records_fit : (S+2)*blocks D + 2*D + D ≤ b := by
  have hd := s.large
  have hs := s.width
  have h := s.reserve
  have t : 2*((S+2)*blocks D) ≤ b := by
    rw [← mul_assoc,mul_comm _ (blocks D),blocks]
    refine le_trans (Nat.mul_le_mul_left _ (show 2*(S+2) ≤ 2^3*S by omega)) ?_
    rw [← mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans s.room
  omega

end Scale
end ProbeBounds.Time
