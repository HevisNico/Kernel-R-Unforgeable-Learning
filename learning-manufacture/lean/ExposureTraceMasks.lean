module

public import ArithTraceParity

/-! Project the elementary inverse parity estimate through a
surjective binary map, retaining the actual mask support. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V J : Type} [Field E] [Fintype E] [Algebra F E]
  [AddCommGroup V] [Module F V] [DecidableEq J] [Fintype J]

theorem sparse_parity {P : E →ₗ[F] V}
    (hp : Function.Surjective P) {v : J → E} (hv : Function.Injective v)
    (L : Mask (J → V)) (hn : L ≠ 0) :
    |𝔼 x : E, sign (L (fun j => P (x+v j)⁻¹))| ≤ beta (Fintype.card E) (64*(support L).card) := by
  let l := fun j => (part L j).comp P
  have hl (j) (hj : j ∈ support L) : l j ≠ 0 := by
    intro he
    apply (mem_filter.mp hj).2
    ext z
    obtain ⟨x,rfl⟩ := hp z
    exact DFunLike.congr_fun he x
  simp_rw [decompose L]
  exact BinarySum.parity _ _ l (support_nonempty hn) hv.injOn hl

theorem inverse_bias {P : E →ₗ[F] V}
    (hp : Function.Surjective P) {v : J → E} (hv : Function.Injective v) :
    Bias (fun x : E => fun j => P (x+v j)⁻¹) (beta (Fintype.card E) (64*Fintype.card J)) := by
  intro L hn
  exact (sparse_parity hp hv L hn).trans (beta_mono (Nat.mul_le_mul_left _ (card_le_univ _)))

end Exposure.TraceBounds
