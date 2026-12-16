module

public import ExposureSmall
public import Mathlib.Data.Nat.Sqrt

/-! Dyadic precisions for the logarithmic range. A uniform sixth power
estimate covers both linear gaps and the square-root output loss. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {m k b r K n : ℕ}

private theorem sixth (hm : 80 ≤ m) : 5 * (16 * (m+1)^2)^3 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    have h := Nat.pow_le_pow_left (show 10*(i+1+1) ≤ 11*(i+1) by omega) 6
    rw [mul_pow,mul_pow] at h
    rw [pow_succ 2 i]
    simp only [mul_pow,← pow_mul] at ih ⊢
    norm_num at h ih ⊢
    omega

theorem overhead (hm : 80 ≤ m) (hk : k+2 ≤ 16*(m+1)^2) :
    3+4*(k+2:ℝ)^3 ≤ 2^m := by
  have he : 3+4*(k+2)^3 ≤ 2^m := by
    have hu := Nat.pow_le_pow_left hk 3
    have hv := Nat.pow_le_pow_left (show 2 ≤ k+2 by omega) 3
    have ht := sixth hm
    omega
  exact_mod_cast he

theorem candidate_precision (hm : 80 ≤ m) (hk : k+2 ≤ 16*(m+1)^2)
    (hr : r+m+2*b ≤ k) :
    (2:ℝ)^r * (3+4*(k+2:ℝ)^3) ≤ 2^k * (1/2^b)^2 := by
  have he := mul_le_mul_of_nonneg_left (overhead hm hk) (show (0:ℝ) ≤ 2^r by positivity)
  refine he.trans ?_
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),← pow_add,← pow_mul,
    mul_comm b,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hr

theorem transcript_precision (hm : 80 ≤ r) (hk : k+2 ≤ 16*(r+1)^2)
    (hr : r+2*b ≤ k) :
    3*(2:ℝ)^r + 4*(k+2:ℝ)^3 ≤ 2^k * (2/2^b)^2 := by
  have he := overhead hm hk
  refine le_trans (show 3*(2:ℝ)^r + 4*(k+2:ℝ)^3 ≤ 4*2^r by linarith) ?_
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,← pow_mul,
    mul_comm b,← pow_add,mul_comm ((2:ℝ)^k)]
  nlinarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr]

theorem half_output (hK : K = Nat.log 2 n/2) (hk : 320 ≤ k) (hle : k ≤ K) :
    ∃ f : Word n → Word (k/2), TableLaw f K 0 ∧
      Transcript (n-k) f (2/2^(k/4)+1/2^K) ∧ Secure (n-k) f (1/2^(k/8)+1/2^K) := by
  have hn := Nat.log_le_self 2 n
  obtain ⟨f,hl,ht,hc⟩ := polynomial_bounds (by omega) hK (by omega) (by omega : 2 ≤ k)
    hle (by omega : k/2 ≤ k)
  refine ⟨f,hl,ht _ (by positivity) ?_ (transcript_precision (by omega) ?_ (by omega)),
    hc _ (by positivity) ?_ (candidate_precision (m := k/4) (by omega) ?_ (by omega))⟩
  · exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  · nlinarith [show k ≤ 2*(k/2)+1 by omega]
  · exact (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans (by norm_num)
  nlinarith [show k ≤ 4*(k/4)+3 by omega]

theorem near_full_output (hK : K = Nat.log 2 n/2) (hk : 160 ≤ k.sqrt) (hle : k ≤ K) :
    ∃ f : Word n → Word (k-k.sqrt), TableLaw f K 0 ∧
      Secure (n-k) f (1/2^(k.sqrt/4)+1/2^K) := by
  have hn := Nat.log_le_self 2 n
  have := Nat.sqrt_le_self k
  obtain ⟨f,hl,_,hc⟩ := polynomial_bounds (by omega) hK (by omega) (by omega : 2 ≤ k)
    hle (by omega : k-k.sqrt ≤ k)
  refine ⟨f,hl,hc _ (by positivity)
    ((div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans (by norm_num))
    (candidate_precision (m := k.sqrt/2) (by omega) ?_ (by omega))⟩
  have h := Nat.lt_succ_sqrt k
  nlinarith [Nat.pow_le_pow_left (show k.sqrt+1 ≤ 2*(k.sqrt/2+1) by omega) 2]

end Exposure
