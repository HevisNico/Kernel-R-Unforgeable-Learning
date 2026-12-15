module

public import SharpBox
public import TimeScale

/-! A dyadic choice of the panel size, rank scale and block count. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Sharp
open Binary Quartic
variable {K H n N c t S b C T : ℕ}

def panel (K n t : ℕ) := n / 2^((8*K+40)*t)
def free (K b t : ℕ) := 2^((7*K+37)*t)*b

structure Budget (K n t S b : ℕ) : Prop where
  large : 8 ≤ t
  big : 1024*(K+5) ≤ t
  width : 1 ≤ S
  room : 2^(8*t)*S ≤ b
  low : 2^((8*K+40)*t)*b ≤ n
  high : n ≤ 2^((8*K+41)*t)*b

theorem choose_scale (hd : 8 ≤ t) (big : 1024*(K+5) ≤ t) (hs : 1 ≤ S) (len : 2^((8*K+50)*t)*S ≤ N)
    (dn : N ≤ 2*n) : Budget K n t S (panel K n t) := by
  have room : 2^(8*t)*S ≤ panel K n t := by
    rw [panel,Nat.le_div_iff_mul_le (by positivity)]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [mul_right_comm _ S,← pow_add,← mul_assoc,← pow_succ']
    exact (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by decide) (by simp only [add_mul,mul_assoc]; omega))).trans
      (len.trans dn)
  have pos : 0 < panel K n t := lt_of_lt_of_le (by positivity) room
  refine ⟨hd,big,hs,room,Nat.mul_div_le _ _,?_⟩
  have u := Nat.lt_mul_of_div_lt (show n / 2^((8*K+40)*t) < panel K n t + 1 from Nat.lt_succ_self _)
    (by positivity)
  rw [mul_comm] at u
  refine u.le.trans ((Nat.mul_le_mul_left _ (by omega : panel K n t+1 ≤ 2*panel K n t)).trans ?_)
  rw [← mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by simp only [add_mul,mul_assoc]; omega))

namespace Budget
variable (s : Budget K n t S b)
include s

theorem positive : 0 < b := lt_of_lt_of_le (Nat.mul_pos (by positivity) s.width) s.room

theorem reserve : 1024*(K+5)*t ≤ 2^t ∧ 2^t ≤ b := by
  have hd := s.large
  refine ⟨(Nat.mul_le_mul_right t s.big).trans (by rw [← sq]; exact square_le_power (by omega)),?_⟩
  exact (Nat.pow_le_pow_right (by decide) (by omega : t ≤ 8*t)).trans
    ((Nat.le_mul_of_pos_right _ s.width).trans s.room)

theorem fit : 128*((K+4)*t)+4 ≤ 2^t := by
  have hd := s.large
  apply le_trans _ s.reserve.1
  simp only [add_mul,mul_assoc]
  omega

theorem space : 2^(8*((K+4)*t)+12+t)*b ≤ n := by
  have hd := s.large
  apply le_trans _ s.low
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by simp only [add_mul,mul_assoc]; omega))

theorem free_bounds :
    2*b ≤ free K b t ∧ free K b t ≤ n ∧ n ≤ 2^((K+4)*t)*free K b t ∧
    2^(((K+2)*t+t))*free K b t ≤ n := by
  have hd := s.large
  unfold free
  refine ⟨Nat.mul_le_mul_right b (Nat.le_self_pow (by simp only [add_mul]; omega) _),
    (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) (by simp only [add_mul,mul_assoc]; omega))).trans s.low,?_,?_⟩
  · rw [← mul_assoc,← pow_add,show (K+4)*t+(7*K+37)*t = (8*K+41)*t by ring]
    exact s.high
  rw [← mul_assoc,← pow_add,show ((K+2)*t+t)+(7*K+37)*t = (8*K+40)*t by ring]
  exact s.low

theorem rank_size (den : denominator (3*c) ≤ t) :
    16*((K+4)*t)*b ∈ admissible n (3*c) (Binary.scale n) := by
  have hd := s.large
  have hb : (8*K+41)*t ≤ b := by
    apply le_trans _ (s.reserve.1.trans s.reserve.2)
    simp only [add_mul,mul_assoc]
    omega
  have k : 256 * Binary.scale n ≤ 4 * (16*((K+4)*t)*b) := by
    have lt : n < 2^((8*K+41)*t+b) := by
      rw [pow_add]
      exact s.high.trans_lt (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity))
    have l : Binary.scale n ≤ (8*K+41)*t+b := by
      have pn : 0 < n := lt_of_lt_of_le (by have := s.positive; positivity) s.low
      have q := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.pow_log_le_self 2 pn.ne').trans_lt lt)
      unfold Binary.scale
      omega
    have a := Nat.mul_le_mul_right b (show 8 ≤ (K+4)*t by rw [add_mul]; omega)
    rw [mul_assoc 16]
    omega
  have upper : t*(4*(16*((K+4)*t)*b)) ≤ n := by
    rw [show t*(4*(16*((K+4)*t)*b)) = (t*(64*((K+4)*t)))*b by ring]
    have v := Nat.mul_le_mul (Nat.lt_two_pow_self.le : t ≤ 2^t)
      (show 64*((K+4)*t) ≤ 2^t by have := s.fit; omega)
    rw [← pow_add] at v
    exact (Nat.mul_le_mul_right _ (v.trans (Nat.pow_le_pow_right (by decide)
      (by rw [add_mul]; omega)))).trans s.low
  have u := (Nat.le_mul_of_pos_left _ (show 0 < t by omega)).trans upper
  have := s.positive
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have : 0 < 16*((K+4)*t)*b := (by positivity); omega),
    k,(Nat.mul_le_mul_right _ den).trans upper⟩

theorem records_fit (hh : H ≤ t) : (S+2*H)*blocks t + 2*((K+2)*t) + t ≤ b := by
  have hd := s.large
  have hs := s.width
  have x : 2*((S+2*H)*blocks t) ≤ b := by
    rw [← mul_assoc,mul_comm _ (blocks t),blocks]
    have a := Nat.le_mul_of_pos_right (2^t) hs
    have d := Nat.le_mul_of_pos_left S (by positivity : 0 < 2^t)
    have e : t ≤ 2^t := Nat.lt_two_pow_self.le
    refine le_trans (Nat.mul_le_mul_left _ (show 2*(S+2*H) ≤ 2^(3+t)*S by
      rw [pow_add,mul_assoc]; omega)) ?_
    rw [← mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans s.room
  have y := s.reserve.1.trans s.reserve.2
  simp only [add_mul,mul_assoc] at x y ⊢
  omega

end Budget
end ProbeBounds.Time.Sharp
