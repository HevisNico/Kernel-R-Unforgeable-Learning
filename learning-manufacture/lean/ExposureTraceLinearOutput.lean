module

public import ExposureTraceCandidate

/-! For every sufficiently large unread dimension, including k=n,
the prescribed half of the capped dimension gives linear length
and exponentially small advantage. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n K k r a b d h t u : ℕ}

theorem linear_output (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P)
    (hq : Fintype.card V = 2^(min k (n/1024) / 2)) (hk : k ≤ n)
    (hm : 6400 ≤ min k (n/1024)) :
    k/2048 ≤ min k (n/1024)/2 ∧
    Secure (n-k) (inverse B P) (3/2^(min k (n/1024)/8)) := by
  let m := min k (n/1024)
  have he : 6400 ≤ m := hm
  have hn : 1024*m ≤ n := by unfold m; omega
  have hs : 80 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
  have hl := (Nat.mul_le_mul_right m.sqrt hs).trans (Nat.sqrt_le m)
  have hu : (10+4)*m ≤ m/8*2^(10-3) := by omega
  have hv := candidate B hp hq hs (by decide : 10 ≤ 10) hn (b := m/8) (a := m/8)
    (by omega) hu (by change m/2+m/8+m.sqrt+2*(m/8) ≤ m; omega)
  refine ⟨by omega,?_⟩
  intro f hf
  exact hv f (fun y => (hf y).pad (by unfold m; omega))

end Exposure.TraceBounds
