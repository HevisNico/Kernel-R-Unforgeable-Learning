module

public import ExposureTraceRelativeLoss

/-! With sublinear unread dimension, the same projected inverse
achieves vanishing error and a vanishing fraction of bits lost.
The scale and the output length are integer functions of n and k. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n K k r a b d h t u : ℕ}

theorem near_full_output (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^length n k)
    (hk : 80 ≤ k.sqrt) (hu : 4 ≤ u) (hs : 8*u ≤ k.sqrt) (hn : 2^(80*u)*k ≤ n) :
    u*(k-length n k) ≤ 2*k ∧ Secure (n-k) (inverse B P) (3/2^(k.sqrt/2)) := by
  have ht := Nat.sqrt_le_self k
  have h := scale_ge hs (by omega) hn
  have hm := hu.trans h
  obtain ⟨hl,hr⟩ := relative_loss rfl hk hm
  have hh : 80*scale n k ≤ Nat.log 2 (n/k) := by unfold scale; omega
  have hn' : 2^(80*scale n k)*k ≤ n := by
    have hc := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr hn
    have hp : n/k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hc)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp
      ((Nat.pow_le_pow_right (by decide) hh).trans (Nat.pow_log_le_self _ hp))
  exact ⟨(Nat.mul_le_mul_right _ h).trans hl,
    candidate B hp hq hk (by omega) hn' (Nat.le_add_left _ _) (ratio_slack hm) hr⟩

end Exposure.TraceBounds
