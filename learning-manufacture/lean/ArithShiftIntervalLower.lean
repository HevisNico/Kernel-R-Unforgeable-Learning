module

public import ArithShiftInterval

/-! For any public origin, predicting square status given ordinary
binary digits of the offset requires logarithmic paid time per bit. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
open Interleaved
variable {n p S T T₀ M a : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem interval_lower (a₀ : ZMod p) (hp : 2^n < p) (hp' : p < 2^(n+1))
    (D : Ω → Interleaved (Fin n) Q) (out : Ω → Q × Tape Q T a → ℝ)
    (unit : ∀ c q, |out c q| ≤ 1) (hS : 0 < Interleaved.budget n S a)
    (hM : M = multiplier n (Interleaved.budget n S a)) (hm : 130 ≤ M)
    (hd : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).paid a T x ≤ T₀)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 18/((M-1 : ℕ):ℝ) < |(∑ i ∈ range (2^n), offsetScore D out a₀ μ i)/(2:ℝ)^n|) :
    n * Nat.log 2 (n/Interleaved.budget n S a) < 280*T₀ := by
  let k := M-1
  let d := n/65 + 1
  have he : 129 ≤ k := by unfold k; omega
  have hs : 4*(2^(70*k)*Interleaved.budget n S a) ≤ n := by
    refine le_trans ?_ (multiplier_scale (by omega) hS)
    rw [← mul_assoc,show 4 = 2^2 by decide,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  have hl := Nat.le_mul_of_pos_right (2^(70*k)) hS
  have hn := Nat.lt_two_pow_self (n := 70*k)
  have hlo : n ≤ 2*(64*d) := by unfold d; omega
  have hhi : 64*d+k ≤ n := by unfold d; omega
  have hq : 2^(64*d) < p := (Nat.pow_le_pow_right (by decide) (by omega : 64*d ≤ n)).trans_lt hp
  have hupp : p ≤ 2^(65*d) :=
    hp'.le.trans (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  have hlow : k*2^(64*d) ≤ 2^n := by
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := k)).le).trans ?_
    rw [mul_comm,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hhi
  have hw' : 0 < Interleaved.budget (64*d) S a := by
    by_cases h : a = 0
    · simpa [Interleaved.budget,h] using hS
    exact (Nat.pos_of_ne_zero h).trans_le slots_le
  have hb : Interleaved.budget (64*d) S a ≤ Interleaved.budget n S a := by
    unfold Interleaved.budget
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.clog_mono_right _ (Nat.pow_le_pow_left (by omega) _)) _) _)) _
  have hx : 2^(70*k)*(2*Interleaved.budget (64*d) S a) ≤ 64*d := by
    rw [mul_left_comm]
    have := Nat.mul_le_mul_left (2^(70*k)) hb
    omega
  have hc : (k-1)*(64*d) < T₀ := by
    by_contra! h
    have hh := horizon D ht μ hμ
    have := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (70*k))).trans hx
    have := slots_le (n := 64*d) (S := S) (a := a)
    have hT : T ≤ k*(64*d) := by
      rw [show k = k-1+1 by omega,add_mul,one_mul]
      omega
    exact ha.not_ge (interval a₀ hq hupp hlow D out unit he hw' hx hd hT μ hu hμ)
  have hd' : Nat.log 2 (n/Interleaved.budget n S a) ≤ 140*(k-1) := by
    unfold k
    unfold multiplier at hM
    omega
  refine (Nat.mul_le_mul hlo hd').trans_lt ?_
  rw [show 2*(64*d)*(140*(k-1)) = 280*((k-1)*(64*d)) by ring]
  exact Nat.mul_lt_mul_of_pos_left hc (by decide)

end CharacterSum

end Arithmetic
