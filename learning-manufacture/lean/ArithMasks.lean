module

public import ArithPoles

/-! Pulling back a parity to its nonzero coordinate masks. Repeated indices
are combined before bounding the number of poles. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {E V J : Type} [Field E] [Fintype E] [Algebra F E]
  [AddCommGroup V] [Module F V] [DecidableEq J] [Fintype J]

def part (L : Mask (J → V)) (j : J) : Mask V :=
  L.comp (LinearMap.single F (fun _ => V) j)

def support (L : Mask (J → V)) := univ.filter (fun j => part L j ≠ 0)

omit [Fintype J] in
theorem part_apply (L : Mask (J → V)) (j : J) (v : V) :
    part L j v = L (Pi.single j v) := rfl

theorem decompose (L : Mask (J → V)) (z : J → V) :
    L z = ∑ j ∈ support L, part L j (z j) := by
  have he : z = ∑ j, Pi.single j (z j) := by
    funext i; simp [Finset.sum_apply,Pi.single_apply]
  refine Eq.trans (congrArg L he) ?_
  rw [map_sum]
  simp_rw [← part_apply]
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  have : part L j = 0 := by simpa [support] using hj
  rw [this]; rfl

theorem support_nonempty {L : Mask (J → V)} (hn : L ≠ 0) : (support L).Nonempty := by
  by_contra he
  apply hn
  apply LinearMap.ext
  intro z
  rw [decompose,not_nonempty_iff_eq_empty.mp he,sum_empty]; rfl

theorem sparse_parity (hw : SimplePoleBound E) {P : E →ₗ[F] V}
    (hp : Function.Surjective P) {v : J → E} (hv : Function.Injective v)
    (L : Mask (J → V)) (hn : L ≠ 0) :
    |𝔼 x : E, sign (L (fun j => P (x+v j)⁻¹))| ≤ beta (Fintype.card E) (support L).card := by
  let l := fun j => (part L j).comp P
  have hl (j) (hj : j ∈ support L) : l j ≠ 0 := by
    intro he
    apply (mem_filter.mp hj).2
    ext z
    obtain ⟨x,rfl⟩ := hp z
    exact DFunLike.congr_fun he x
  simp_rw [decompose L]
  exact parity hw _ _ l (support_nonempty hn) hv.injOn hl

theorem inverse_bias (hw : SimplePoleBound E) {P : E →ₗ[F] V}
    (hp : Function.Surjective P) {v : J → E} (hv : Function.Injective v) :
    Bias (fun x : E => fun j => P (x+v j)⁻¹) (beta (Fintype.card E) (Fintype.card J)) := by
  intro L hn
  exact (sparse_parity hw hp hv L hn).trans (beta_mono (card_le_univ _))

end Arithmetic
