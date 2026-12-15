module

public import SmallBoolean

/-! A finite exponent in terms of the data length and the number of passes. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

variable {k n S a N c T : ℕ}

def divisor (k : ℕ) := 2^(9*k+104)*k^72

theorem regime (hk : 16 ≤ k) (hs : 1 ≤ S)
    (len : divisor k*k^8*S ≤ n) :
    Regime k (Binary.scale k) n (n / divisor k) S := by
  let l := Binary.scale k
  have pk : 0 < k := by omega
  have pd : 0 < divisor k := by unfold divisor; positivity
  have lo : 5 ≤ l := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2)
    (by simpa using hk : 2^4 ≤ k))
  have hi : l ≤ k := Nat.log_lt_self 2 pk.ne'
  have kl : k ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide) _).le
  have up : 2^l ≤ 2*k := by
    unfold l Binary.scale
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pk.ne')
  have e : 2^(shift k l+depth k l+8*l+8) ≤ divisor k := by
    rw [show shift k l+depth k l+8*l+8 = (9*k+32)+l*72 by unfold shift depth; ring,
      pow_add,pow_mul]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)).trans_eq ?_
    rw [mul_pow,← mul_assoc,← pow_add,show 9*k+32+72 = 9*k+104 by omega]
    rfl
  have q := (Nat.le_mul_of_pos_right _ hs).trans len
  refine ⟨hk,lo,hi,kl,(Nat.le_div_iff_mul_le pd).mpr (by rw [mul_comm]; exact q),?_,?_⟩
  · have v : 2^(shift k l+8*l+4) ≤ divisor k :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans e
    exact (Nat.mul_le_mul_right _ (v.trans (Nat.le_mul_of_pos_right _ (by positivity)))).trans len
  exact (Nat.mul_le_mul_right _ e).trans (Nat.mul_div_le _ _)

variable {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem finite (μ : Law Ω) (P : Ω → Strategy N c Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (hk : 16 ≤ k) (den : denominator (3*c) ≤ k) (hs : 1 ≤ S)
    (hw : Fintype.card Q ≤ 2^S) (cap : T ≤ k*data N c)
    (len : divisor k*k^8*S ≤ data N c) :
    ∑ w, μ.weight w * (𝔼 s, correlation (P w) T s) ≤ ((2:ℝ)^(data N c / divisor k))⁻¹ :=
  randomized μ P hc en (regime hk hs len) den hw cap

end ProbeBounds.Time.Small
