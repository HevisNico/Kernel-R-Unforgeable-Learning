module

public import ExposureCorners

/-! Changing one table entry affects at most sixteen translated cubes.
A flip at the origin cancels the independent mean on free directions. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module F V]

def cornersSum (h : Four → V) (f : V → F) := ∑ x, corner h x f

omit [Module F V] in
theorem cube_oscillation (h : Four → V) :
    BoundedChanges 32 (fun z => cornersSum h (coords V z)) := by
  intro i z
  let S := (univ : Finset Four).powerset.image (fun t => i - ∑ j ∈ t, h j)
  let f := coords V (Function.update z i true)
  let g := coords V (Function.update z i false)
  have he (x : V) : |corner h x f - corner h x g| ≤ if x ∈ S then 2 else 0 := by
    split
    · exact (abs_sub _ _).trans (by simp [corner,abs_sign]; norm_num)
    next hn =>
      have hh : faceMask h x f = faceMask h x g := by
        rw [mask_apply,mask_apply]
        apply sum_congr rfl
        intro t ht
        have hx : nodes h x t ≠ i := fun e => hn (mem_image.mpr
          ⟨t,ht,(sub_eq_iff_eq_add.mpr e.symm)⟩)
        change bit (Function.update z i true (nodes h x t)) =
          bit (Function.update z i false (nodes h x t))
        simp [hx]
      simp [corner,hh]
  change |(∑ x, corner h x f) - ∑ x, corner h x g| ≤ 32
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => he x)).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter]
  have hc : S.card ≤ 16 := card_image_le.trans (by rw [card_powerset,card_univ]; decide)
  have hd : (S.card:ℝ) ≤ 16 := by exact_mod_cast hc
  linarith

omit [Module F V] in
theorem cube_mean {h : Four → V} (hh : Free h) :
    (𝔼 z, cornersSum h (coords V z)) = 0 := by
  have he := Fintype.expect_equiv (coords V) (fun z => cornersSum h (coords V z))
    (cornersSum h) (fun _ => rfl)
  rw [he]
  unfold cornersSum
  rw [avg_sum]
  exact sum_eq_zero fun x _ => cancel_mask (corner_nonzero hh x)

end Exposure
