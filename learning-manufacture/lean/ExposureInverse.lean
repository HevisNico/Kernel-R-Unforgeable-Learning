module

public import ArithMasks

/-! A projected inverse in an arbitrary binary input basis and any surjective
linear output coordinates. The only analytic input is the simple-pole estimate. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V I : Type} [Field E] [Fintype E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Fintype I] [DecidableEq I] {K : ℕ}

def inverse (B : (I → F) ≃ₗ[F] E) (P : E →ₗ[F] V) (x : Bits I) :=
  P (B (coords I x))⁻¹

def shifts (B : (I → F) ≃ₗ[F] E) (s : Finset I) (z : Bits ↥s) :=
  B (vector s z)

omit [Fintype I] [Fintype E] in
theorem shifts_injective (B : (I → F) ≃ₗ[F] E) (s : Finset I) :
    Function.Injective (shifts B s) := B.injective.comp (vector_inj s)

omit [Fintype I] [Fintype E] in
theorem inverse_table (B : (I → F) ≃ₗ[F] E) (P : E →ₗ[F] V) (s : Finset I)
    (x : Bits I) : table (inverse B P) s x =
      fun z => P (B (coords I x) + shifts B s z)⁻¹ := by
  funext z; simp only [table,inverse,coords_shift,map_add,shifts]

theorem table_parity (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (s : Finset I)
    (L : Mask (Bits ↥s → V)) (hn : L ≠ 0) :
    |𝔼 x, sign (L (table (inverse B P) s x))| ≤ beta (Fintype.card E) (support L).card := by
  refine le_trans (le_of_eq ?_) (sparse_parity hw hp (shifts_injective B s) L hn)
  have he (x) := inverse_table B P s x
  simp_rw [he]
  exact congrArg abs (Fintype.expect_equiv ((coords I).trans B.toEquiv) _ _ (fun _ => rfl))

variable [Fintype V]

def delta (q R M : ℕ) := Real.sqrt (((R:ℝ)^M-1)*beta q M ^ 2)/2

theorem inverse_law (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (K : ℕ) :
    TableLaw (inverse B P) K (delta (Fintype.card E) (Fintype.card V) (2^K)) := by
  intro s hs p
  have hc : Fintype.card (Bits ↥s) = 2^K := by simp [Bits,hs]
  have hb : Bias (table (inverse B P) s) (beta (Fintype.card E) (2^K)) := by
    intro L hn
    exact (table_parity hw B hp s L hn).trans
      (beta_mono ((card_le_univ _).trans_eq hc))
  have hh := hb.event p
  rwa [Fintype.card_fun,hc,Nat.cast_pow] at hh

end Exposure
