module

public import ExposureTraceDecay
public import ExposureSharp

/-! The finite candidate-first criterion for a projected inverse
now follows from the sparse moment estimate alone. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n k r d e t g : ℕ} {D ε : ℝ}

theorem projected_bound (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hn : 80 ≤ n) (hk : k+e ≤ n) (ht : 0 < t) (ht' : t ≤ n)
    (hm : t*2^r ≤ 2^(k+e)) (hc : 4*((k+e+r)*t) ≤ n)
    (hD : 0 ≤ D) (hd : (alternatives n k e:ℝ) ≤ D^t)
    (he : 0 ≤ ε) (hs : 12*D*t*2^r ≤ (2:ℝ)^(k+e)*ε^2) :
    Secure (n-k) (inverse B P) ε := by
  have hb (s : Finset (Fin n)) : Sparse (table (inverse B P) s) (2*t) (beta (2^n) (64*(2*t))) := by
    intro L hL hs
    have hu := table_parity B hp s L hL
    rw [field_size B] at hu
    exact hu.trans (beta_mono (Nat.mul_le_mul_left _ hs))
  rw [show n-k = n-(k+e)+e by omega]
  refine adaptive_bound (k := k) (t := t) (by rw [Fintype.card_fin]; omega)
    (fun s _ => hb s) (beta_pos (by positivity) (by omega)) ht ?_ ?_ hD ?_ he ?_
  · rw [hq]; exact_mod_cast hm
  · rw [hq,Nat.cast_pow,Nat.cast_ofNat,← pow_add]; exact moment_error hn ht' hc
  · rwa [Fintype.card_fin]
  rwa [hq,Nat.cast_pow,Nat.cast_ofNat]

theorem sharp_inverse (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hn : 80 ≤ n) (hk : k+e ≤ n) (ht : 0 < t) (ht' : t ≤ n)
    (hc : 4*((k+e+r)*t) ≤ n) (h₁ : n ≤ 2^d) (h₂ : (k+e)*d ≤ t)
    (hg : 2*(k+2) ≤ 2^g) (hl : t ≤ g*2^e) (hu : g*2^e ≤ 2*t)
    (hm : g*2^r ≤ 2^k) (he : 0 ≤ ε) (hs : 96*g*2^r ≤ (2:ℝ)^k*ε^2) :
    Secure (n-k) (inverse B P) ε := by
  have hq' : t*2^r ≤ 2^(k+e) := by
    rw [pow_add]
    refine (Nat.mul_le_mul_right _ hl).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hm
  refine projected_bound B hp hq hn hk ht ht' hq' hc (by norm_num)
    (count_choices h₁ h₂ hg hu) he ?_
  have hl' : (t:ℝ) ≤ g*2^e := by exact_mod_cast hl
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right hl' (show (0:ℝ) ≤ 2^r by positivity),
    mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ 2^e by positivity)]

end Exposure.TraceBounds
