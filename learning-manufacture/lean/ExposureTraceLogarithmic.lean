module

public import ExposureTraceLogScale

/-! Small faces of the projected inverse. The residual loss is
at most twice the reciprocal of the size of the stopping face. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n K k r a b d h t u : ℕ}

theorem logarithmic (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hK : K = Nat.log 2 n/2) (hk : 10 ≤ k) (hle : k ≤ K) (hr : r ≤ k)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 2) :
    (3*2^r + 4*(k+2:ℝ)^3 ≤ 2^k*ε^2 → Transcript (n-k) (inverse B P) (ε+2/2^K)) ∧
    (2^r * (3+4*(k+2:ℝ)^3) ≤ 2^k*ε^2 → Secure (n-k) (inverse B P) (ε+2/2^K)) := by
  obtain ⟨hl,hu,hm,hc⟩ := log_scale hK (by omega) (hr.trans hle)
  have heq : k+(K-k) = K := by omega
  have hh := small_inverse B hp hq (e := K-k) (a := slack K) (by omega) hr (by omega)
    (by rwa [heq]) (by rwa [heq]) he he'
  rw [heq] at hh
  constructor
  · intro hs f hf
    refine (hh.1 hs f hf).trans ?_
    have ht := (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (n.choose K))
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r))) (by positivity)).trans hc
    exact (add_le_add le_rfl ht).trans_eq (by ring)
  intro hs f hf
  exact (hh.2 hs f hf).trans ((add_le_add le_rfl hc).trans_eq (by ring))

theorem half_transcript (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^(k/2))
    (hK : K = Nat.log 2 n/2) (hk : 320 ≤ k) (hle : k ≤ K) :
    Transcript (n-k) (inverse B P) (2/2^(k/4)+2/2^K) := by
  refine (logarithmic B hp hq hK (by omega) hle (by omega) (by positivity)
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))).1 ?_
  exact transcript_precision (by omega) (by nlinarith [show k ≤ 2*(k/2)+1 by omega]) (by omega)

end Exposure.TraceBounds
