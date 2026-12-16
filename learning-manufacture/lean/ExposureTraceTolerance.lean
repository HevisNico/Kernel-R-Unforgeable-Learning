module

public import ExposureTraceLogarithmic

/-! The projected inverse has the same constant output loss at a
fixed transcript tolerance as the interpolation construction. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n K k r a b d h t u : ℕ}

theorem transcript_tolerance (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hK : K = Nat.log 2 n/2) (hk : k ≤ K) (hr : 84 ≤ r)
    (hl : k ≤ 2*r) (hu : r ≤ k) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 4*(2:ℝ)^r ≤ 2^k * ε^2) :
    Transcript (n-k) (inverse B P) ε := by
  have hh := overhead (k := k) (m := r-4) (by omega) (by
    nlinarith [show r-4+4 = r by omega])
  have ht : 16 * (2:ℝ)^(r-4) = 2^r := by
    rw [show (16:ℝ) = 2^4 by norm_num,← pow_add,Nat.add_sub_of_le (by omega)]
  have h₁ : 3*(2:ℝ)^r + 4*(k+2:ℝ)^3 ≤ 2^k * (7*ε/8)^2 := by
    linarith only [hh,ht,hs]
  have h₂ : 2/(2:ℝ)^K ≤ ε/8 := by
    have hu' : 64 ≤ (2:ℝ)^r :=
      (show (64:ℝ) ≤ 2^6 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hb : (2:ℝ)^k * ε^2 ≤ (2^K*ε)^2 := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm ε]
    nlinarith only [hu',hs,hb,show 0 ≤ (2:ℝ)^K * ε by positivity]
  intro f hf
  exact ((logarithmic B hp hq hK (by omega) hk hu (by positivity) (by linarith)).1
    h₁ f hf).trans (by linarith only [h₂])

end Exposure.TraceBounds
