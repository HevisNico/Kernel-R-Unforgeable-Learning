module

public import ExposureRates

/-! At fixed tolerance only the constant number of bits required by the
variance term need be removed. The loss is expressed without real rounding. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {ε : ℝ} {K n k r : ℕ}

theorem transcript_tolerance (hK : K = Nat.log 2 n/2) (hk : k ≤ K) (hr : 84 ≤ r)
    (hl : k ≤ 2*r) (hu : r ≤ k) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 4*(2:ℝ)^r ≤ 2^k * ε^2) :
    ∃ f : Word n → Word r, TableLaw f K 0 ∧ Transcript (n-k) f ε := by
  have hn := Nat.log_le_self 2 n
  obtain ⟨f,hf,ht,_⟩ := polynomial_bounds (by omega) hK (by omega)
    (by omega : 2 ≤ k) hk hu
  have hh := overhead (k := k) (m := r-4) (by omega) (by
    nlinarith [show r-4+4 = r by omega])
  have ht' : 16 * (2:ℝ)^(r-4) = 2^r := by
    rw [show (16:ℝ) = 2^4 by norm_num,← pow_add,Nat.add_sub_of_le (by omega)]
  have he₁ : 3*(2:ℝ)^r + 4*(k+2:ℝ)^3 ≤ 2^k * (7*ε/8)^2 := by
    linarith only [hh,ht',hs]
  have he₂ : 1/(2:ℝ)^K ≤ ε/8 := by
    have hu' : 16 ≤ (2:ℝ)^r :=
      (show (16:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hb : (2:ℝ)^k * ε^2 ≤ (2^K*ε)^2 := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm ε]
    nlinarith [show 0 ≤ (2:ℝ)^K * ε by positivity]
  refine ⟨f,hf,fun b hb => (ht _ (by positivity) (by linarith) he₁ b hb).trans ?_⟩
  linarith

end Exposure
