module

public import ExposureSizeBudget
public import ArithDifferences

/-! A four-direction cube product is a single parity supported on at most
sixteen entries. Independence of the directions makes this parity nontrivial. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module F V]

def nodes (h : Four → V) (x : V) (t : Finset Four) := x + ∑ j ∈ t, h j
def faceMask (h : Four → V) (x : V) : Mask (V → F) :=
  ∑ t ∈ (univ : Finset Four).powerset, LinearMap.proj (nodes h x t)
def corner (h : Four → V) (x : V) (f : V → F) := sign (faceMask h x f)

omit [Module F V] [Fintype V] [DecidableEq V] in
theorem mask_apply (h : Four → V) (x : V) (f : V → F) :
    faceMask h x f = ∑ t ∈ (univ : Finset Four).powerset, f (nodes h x t) := by
  simp [faceMask,LinearMap.sum_apply]

omit [DecidableEq V] [Module F V] in
theorem cube_corner (h : Four → V) (f : V → F) :
    cube (fun x => sign (f x)) h = (𝔼 x, corner h x f) := by
  simp only [corner,mask_apply,Exposure.sign_sum,nodes,cube]

omit [Fintype V] [Module F V] in
theorem corner_nonzero {h : Four → V} (hh : Free h) (x : V) :
    faceMask h x ≠ 0 := by
  let f := fun v : V => if v = x then (1:F) else 0
  intro he
  have ht := DFunLike.congr_fun he f
  rw [mask_apply,sum_eq_single ∅] at ht
  · simp [f,nodes] at ht
  · intro t _ hn
    simp [f,nodes,hh t (nonempty_iff_ne_empty.mpr hn)]
  simp

omit [Module F V] in
theorem corner_mixture (h : Four → V) (x : V) : Mixture 16 (corner h x) := by
  have hs : support (faceMask h x) ⊆ (univ : Finset Four).powerset.image (nodes h x) := by
    intro v hv
    by_contra hn
    apply (mem_filter.mp hv).2
    apply LinearMap.ext
    intro c
    rw [part_apply,mask_apply]
    exact sum_eq_zero fun t ht => by
      have he : nodes h x t ≠ v := fun e => hn (mem_image.mpr ⟨t,ht,e⟩)
      simp [he]
  have hc : (support (faceMask h x)).card ≤ 16 := (card_le_card hs).trans
    (card_image_le.trans (by rw [card_powerset,card_univ]; decide))
  have hu := Mixture.atom (faceMask h x) 1 (by norm_num) hc
  simp only [one_mul] at hu
  exact hu

end Exposure
