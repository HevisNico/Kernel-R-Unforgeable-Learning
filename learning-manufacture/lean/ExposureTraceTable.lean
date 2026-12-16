module

public import ExposureTraceMasks

/-! A table of shifts is close to uniform with an explicit error
from the elementary trace estimate. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V I : Type} [Field E] [Fintype E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Fintype I] [DecidableEq I] {K : ℕ}

theorem table_parity (B : (I → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (s : Finset I)
    (L : Mask (Bits ↥s → V)) (hn : L ≠ 0) :
    |𝔼 x, sign (L (table (inverse B P) s x))| ≤ beta (Fintype.card E) (64*(support L).card) := by
  refine le_trans (le_of_eq ?_) (sparse_parity hp (shifts_injective B s) L hn)
  have he (x) := inverse_table B P s x
  simp_rw [he]
  exact congrArg abs (Fintype.expect_equiv ((coords I).trans B.toEquiv) _ _ (fun _ => rfl))

variable [Fintype V]

def delta (q R M : ℕ) := Real.sqrt (((R:ℝ)^M-1)*beta q (64*M) ^ 2)/2

theorem inverse_law (B : (I → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (K : ℕ) :
    TableLaw (inverse B P) K (delta (Fintype.card E) (Fintype.card V) (2^K)) := by
  intro s hs p
  have hc : Fintype.card (Bits ↥s) = 2^K := by simp [Bits,hs]
  have hb : Bias (table (inverse B P) s) (beta (Fintype.card E) (64*2^K)) := by
    intro L hn
    exact (table_parity B hp s L hn).trans
      (beta_mono (Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq hc)))
  have hh := hb.event p
  rwa [Fintype.card_fun,hc,Nat.cast_pow] at hh

end Exposure.TraceBounds
