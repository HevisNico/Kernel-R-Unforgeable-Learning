module

public import ArithTrialRandom

/-! The time lower bound uses the paid clock alone. Reserve one
multiplier unit for the transcript simulation and the additional slots. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {I Q Ω : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  {a T T₀ S M : ℕ} {f : (I → F) → ℝ} (D : Ω → Interleaved I Q)
  (out : Ω → Q × Tape Q T a → ℝ)

theorem lower (unit : ∀ c s, |out c s| ≤ 1) (hf : ∀ x, |f x| ≤ 1)
    (hS : 0 < budget (Fintype.card I) S a)
    (hM : M = multiplier (Fintype.card I) (budget (Fintype.card I) S a)) (hm : 130 ≤ M)
    (hw : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).paid a T x ≤ T₀)
    (hard : ∀ k b : ℕ, 0 < b → 2^shiftBits k*b ≤ Fintype.card I →
      Twisted (Fintype.card I/2^(k+1)) f (1/2^b))
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 17/((M-1 : ℕ):ℝ) < |∑ c, μ c * 𝔼 x, f x * out c ((D c).run a T x)|) :
    Fintype.card I * Nat.log 2 (Fintype.card I/budget (Fintype.card I) S a) < 280*T₀ := by
  let k := M-1
  let b := Fintype.card I/2^shiftBits k
  have hk : 129 ≤ k := by unfold k; omega
  have hn : 2^(70*k)*(2*budget (Fintype.card I) S a) ≤ Fintype.card I := by
    refine le_trans ?_ (multiplier_scale (by omega) hS)
    rw [← mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  obtain ⟨_,hb,he⟩ := program_scale hk (by positivity) hn rfl (rfl : b = _)
  have hl : k ≤ b := by
    have := Nat.le_mul_of_pos_left (2^(4*k)) (by omega : 0 < 2*budget (Fintype.card I) S a)
    have := Nat.lt_two_pow_self (n := 4*k)
    omega
  have hs : 2^shiftBits k*b ≤ Fintype.card I := by
    unfold b
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hu' : (k-1)*Fintype.card I < T₀ := by
    by_contra! h
    have hq := horizon D ht μ hμ
    have hj := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (70*k))).trans hn
    have hh := slots_le (n := Fintype.card I) (S := S) (a := a)
    have hc : T ≤ k*Fintype.card I := by
      rw [show k = k-1+1 by omega,add_mul,one_mul]
      omega
    exact ha.not_ge ((random D out unit hf hk hS hn hw hc rfl (hard k b hb hs) μ hu hμ).trans
      (error_rate (by omega) hl))
  have hd : Nat.log 2 (Fintype.card I/budget (Fintype.card I) S a) ≤ 280*(k-1) := by
    unfold k
    unfold multiplier at hM
    omega
  refine (Nat.mul_le_mul_left _ hd).trans_lt ?_
  rw [mul_comm (Fintype.card I),mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hu' (by decide)

end Interleaved

end Arithmetic
