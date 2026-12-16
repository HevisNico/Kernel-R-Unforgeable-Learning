module

public import ArithTraceCubes

/-! Every degree-four twist of a projected inverse satisfies the
dyadic two-tree estimate, with no external character-sum input. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E]
  {m k b : ℕ}

theorem inverse_tests (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) {p : (I → F) → F} (hp : DegreeAtMost Four p)
    (hb : 0 < b) (hs : 2^shiftBits k*b ≤ Fintype.card I)
    (hm : m = Fintype.card I/2^(k+1)) :
    Tests m (fun x => sign (χ (B x)⁻¹)*sign (p x)) (1/2^b) := by
  have he : Fintype.card E = 2^Fintype.card I := by
    rw [← Fintype.card_congr B.toEquiv,Fintype.card_fun,ZMod.card]
  have hc := (((cancels Four hχ).coordinates B).twist hp)
  rw [he,show Fintype.card Four = 4 by decide] at hc
  apply dyadic_tests hc (beta_pos (by positivity) (by positivity)) hb hs hm
  exact dyadic_room hb hs

end BinarySum

end Arithmetic
