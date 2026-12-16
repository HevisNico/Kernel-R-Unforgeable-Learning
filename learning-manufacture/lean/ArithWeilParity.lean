module

public import ArithPoles
public import ArithWeilSimplePole
public import ArithMasks

/-! Restoring the excluded points gives the original beta bound for arbitrary masks and projections. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


section
open Exposure
open scoped ProbeBounds.Sampling
variable {E J : Type} [Field E] [Fintype E] [Algebra F E]

theorem parity (s : Finset J) (v : J → E) (l : J → Mask E)
    (hs : s.Nonempty) (hv : Set.InjOn v s) (hl : ∀ j ∈ s, l j ≠ 0) :
    |𝔼 x : E, sign (∑ j ∈ s, l j (x+v j)⁻¹)| ≤ beta (Fintype.card E) s.card :=
  Arithmetic.parity (simple_pole_bound E) s v l hs hv hl

end

section
open Exposure
variable {E V J : Type} [Field E] [Fintype E] [Algebra F E]
  [AddCommGroup V] [Module F V] [DecidableEq J] [Fintype J]

theorem sparse_parity {P : E →ₗ[F] V}
    (hp : Function.Surjective P) {v : J → E} (hv : Function.Injective v)
    (L : Mask (J → V)) (hn : L ≠ 0) :
    |𝔼 x : E, sign (L (fun j => P (x+v j)⁻¹))| ≤ beta (Fintype.card E) (support L).card :=
  Arithmetic.sparse_parity (simple_pole_bound E) hp hv L hn

theorem inverse_bias {P : E →ₗ[F] V}
    (hp : Function.Surjective P) {v : J → E} (hv : Function.Injective v) :
    Bias (fun x : E => fun j => P (x+v j)⁻¹) (beta (Fintype.card E) (Fintype.card J)) :=
  Arithmetic.inverse_bias (simple_pole_bound E) hp hv

end

end Arithmetic.Weil
