module

public import ExposureTraceScaleChoice

/-! One output criterion for both small and large unread faces.
It suffices to give a dyadic lower bound for n/k, even when the
unread dimension grows much more slowly than the input length. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n K k r a b d h t u : ℕ}

theorem candidate (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hk : 80 ≤ k.sqrt) (hh : 10 ≤ h) (hn : 2^h*k ≤ n)
    (hb : 3 ≤ b) (hu : (h+4)*k ≤ b*2^(h-3)) (hr : r+b+k.sqrt+2*a ≤ k) :
    Secure (n-k) (inverse B P) (3/2^a) := by
  have hl := Nat.sqrt_le_self k
  by_cases hm : k ≤ Nat.log 2 n/2
  · have hs := candidate_precision hk
      (show k+2 ≤ 16*(k.sqrt+1)^2 by nlinarith [Nat.lt_succ_sqrt k]) (by omega : r+k.sqrt+2*a ≤ k)
    have hv := (logarithmic B hp hq rfl (by omega) hm (by omega) (by positivity)
      ((div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans (by norm_num))).2 hs
    intro f hf
    have he : 2/(2:ℝ)^(Nat.log 2 n/2) ≤ 2/2^a :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (hv f hf).trans ((add_le_add le_rfl he).trans_eq (by ring))
  obtain ⟨d,t,hd,ht,ht',hc,hd'⟩ := moment_choice (by omega) (not_le.mp hm) hh hn hb hu
  have hn' := (Nat.le_mul_of_pos_left k (by positivity : 0 < 2^h)).trans hn
  have ht'' := Nat.le_mul_of_pos_left t (by omega : 0 < k)
  have he := (Nat.mul_le_mul_left 12 ht').trans (exponent_room hk).1
  have hv := large_inverse (a := a) B hp hq (by omega) hn' (by omega) ht (by omega) hc hd
    (exponent_room hk).2 hd' he (by omega)
  intro f hf
  exact (hv f hf).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end Exposure.TraceBounds
