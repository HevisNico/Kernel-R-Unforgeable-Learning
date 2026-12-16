module

public import ArithAnnihilator

/-! After the square substitution the radical is controlled by one monic
quartic over the annihilator. In four directions its size is at most 256. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
variable {E I : Type} [Field E] [Fintype E] [Algebra F E] [DecidableEq I]

omit [Algebra F E] in
theorem quartic_fibres (c y : E) :
    (univ.filter fun w : E => w^4+c*w = y).card ≤ 4 := by
  let p : E[X] := X^4+C c*X-C y
  have hn : p ≠ 0 := by
    intro he
    have hu := congrArg (fun q : E[X] => q.coeff 4) he
    simp [p,coeff_sub,coeff_add,coeff_X_pow] at hu
  have hd : p.natDegree ≤ 4 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
  refine (card_le_card ?_).trans (p.roots.toFinset_card_le.trans ((card_roots' p).trans hd))
  intro w hw
  apply Multiset.mem_toFinset.mpr
  rw [mem_roots hn]
  exact show p.eval w = 0 by simp [p,(mem_filter.mp hw).2]

theorem radical_cover {χ : Mask E} (hχ : χ ≠ 0) (s : Finset I) (h : I → E) :
    ∃ bad : Finset E, bad.card ≤ 2^(2*(s.card+1)) ∧ ∀ v ∉ bad,
      ∃ z, χ (roots s h v * roots s h z * (roots s h z + roots s h v)) ≠ 0 := by
  obtain ⟨c,hc⟩ := represent hχ (squared χ)
  let L := roots s h
  let W := univ.filter (fun w : E => w^4+c*w ∈ annihilator χ L)
  let U := W.image (fun w => w^2)
  refine ⟨univ.filter (fun v => L v ∈ U),?_,?_⟩
  · have hw : W.card ≤ 2^s.card * 4 := (fibres _ _ (quartic_fibres c)).trans
      (Nat.mul_le_mul_right _ (annihilator_card hχ s h))
    refine (fibres _ _ (root_fibres s h)).trans
      ((Nat.mul_le_mul_right _ (card_image_le.trans hw)).trans_eq ?_)
    rw [two_mul,pow_add,pow_succ]; ring
  intro v hv
  obtain ⟨w,hw⟩ := (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨square_inj (E := E),rfl⟩).surjective (L v)
  change w^2 = L v at hw
  by_contra! he
  apply hv
  refine mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩,hw⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
  have hs : χ (c*(w*L z)) = χ ((w*L z)^2) := DFunLike.congr_fun hc _
  change χ ((w^4+c*w)*L z) = 0
  rw [add_mul,mul_assoc c,map_add,hs,← map_add]
  have hh : w^4*L z + (w*L z)^2 = L v * L z * (L z + L v) := by rw [← hw]; ring
  rw [hh]; exact he z

end Arithmetic
