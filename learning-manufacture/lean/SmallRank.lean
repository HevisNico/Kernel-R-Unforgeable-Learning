module

public import SmallScale

/-! Use a larger window parameter to control the exceptional seeds at exponential precision. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

variable {k l n a S c N b : ℕ}

theorem enlarge {d : ℕ} (h : n ≤ 2^d*b) (e : d ≤ b) : n ≤ 2^(2*b) := by
  rw [two_mul,pow_add]
  exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) e) Nat.lt_two_pow_self.le)

namespace Regime
variable (u : Regime k l n a S)
include u

theorem depth_fit : 128*depth k l + 4 ≤ 2^(l+12) := by
  have kl := u.lower
  have big := u.large
  rw [pow_add]
  unfold depth
  have := u.upper
  omega

theorem power : n ≤ 2^(2*panel k l n) := by
  have ka : k ≤ a := (Nat.le_self_pow (by decide : 8 ≠ 0) k).trans u.exponent
  have x : shift k l + 1 ≤ panel k l n := by
    have := u.lower
    have := u.large
    have := u.reserve
    unfold shift depth
    omega
  exact enlarge u.high x

theorem rank (den : denominator (3*c) ≤ k) :
    16*depth k l*panel k l n ∈ admissible n (3*c) (2*panel k l n) := by
  have hd : 16 ≤ depth k l := by unfold depth; have := u.large; omega
  have hb := u.pos
  have lower := Nat.mul_le_mul_right (panel k l n) hd
  have upper : k*(4*(16*depth k l*panel k l n)) ≤ n := by
    rw [show k*(4*(16*depth k l*panel k l n)) =
      (k*(64*depth k l))*panel k l n by ring]
    have v := Nat.mul_le_mul u.upper
      (show 64*depth k l ≤ 2^(l+12) by have := u.depth_fit; omega)
    rw [← pow_add] at v
    exact (Nat.mul_le_mul_right _ (v.trans (Nat.pow_le_pow_right (by decide)
      (by unfold shift depth; omega)))).trans low
  have z := (Nat.le_mul_of_pos_left _ (show 0 < k by have := u.large; omega)).trans upper
  rw [mul_assoc 16] at z
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_,(Nat.mul_le_mul_right _ den).trans upper⟩
  · rw [mul_assoc 16]; omega
  rw [mul_assoc 16]; omega

end Regime

theorem exceptional (hc : 4 ≤ c) (u : Regime k l (data N c) a S)
    (den : denominator (3*c) ≤ k) :
    prob (fun s => ¬ Strong (array N c s) (16*depth k l*panel k l (data N c))) ≤
      ((2:ℝ)^(a+1))⁻¹ := by
  have w : ∃ levels, Window (data N c) (width (index N c)) (Fintype.card Bit)
      (2*panel k l (data N c)) (admissible (data N c) (3*c) (2*panel k l (data N c))) levels := by
    rw [show Fintype.card Bit = 2 from ZMod.card 2]
    exact make_window le_rfl (by omega) (by have := u.pos; positivity) u.power (length_bound hc)
  obtain ⟨_,win⟩ := w
  have h := window_failure (bits (index N c)) nontrivial win
  rw [show Fintype.card Bit = 2 from ZMod.card 2,Nat.cast_ofNat] at h
  refine le_trans ?_ (h.trans ?_)
  · rw [Sampling.indicator,Sampling.indicator]
    refine Finset.expect_le_expect fun s _ => ?_
    split
    next bad =>
      rw [ite_eq_left (fun g => bad (g _ (u.rank den)))]
    split <;> norm_num
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
    (by have := u.reserve; have := u.positive; omega))

end ProbeBounds.Time.Small
