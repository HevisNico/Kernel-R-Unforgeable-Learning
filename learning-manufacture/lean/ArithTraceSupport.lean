module

public import ArithTraceCubes
public import ArithInverseSupport

/-! The certificate estimate for boundedly many block supports
also follows from the elementary binary trace proof. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
open ProbeBounds
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E]
  {S T l k m b : ℕ} {δ : ℝ} {f : (I → F) → ℝ}

theorem inverse_support (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) (D : Recognizes (fun x => sign (χ (B x)⁻¹)) S T l)
    (hk : 129 ≤ multiplier (Fintype.card I) (S+1+4*l)) :
    Fintype.card I * Nat.log 2 (Fintype.card I/(S+1+4*l)) < 140*T := by
  refine certificate_lower D (fun _ => by unfold sign; split <;> simp) hk ?_
  intro k b _ hb hs
  have he : Fintype.card E = 2^Fintype.card I := by
    rw [← Fintype.card_congr B.toEquiv,Fintype.card_fun,ZMod.card]
  have hc := (cancels Four hχ).coordinates B
  rw [he,show Fintype.card Four = 4 by decide] at hc
  have hd := dyadic_room hb hs
  exact ⟨dyadic_tests hc (beta_pos (by positivity) (by positivity)) hb hs rfl hd,
    point_price hc (beta_pos (by positivity) (by positivity)) hb hs rfl hd⟩

end BinarySum

end Arithmetic
