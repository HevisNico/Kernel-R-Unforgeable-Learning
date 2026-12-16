module

public import ArithLast

/-! Every fibre of the subspace polynomial has at most as many points
as the original cube, without an independence requirement. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {E I A B : Type} [Field E] [Fintype E] [Algebra F E] [DecidableEq I]

theorem fibres [Fintype A] [DecidableEq B] (f : A → B) (s : Finset B) {m : ℕ}
    (h : ∀ b, (univ.filter fun a => f a = b).card ≤ m) :
    (univ.filter fun a => f a ∈ s).card ≤ s.card * m := by
  have he : (univ.filter fun a => f a ∈ s) ⊆ s.biUnion (fun b => univ.filter fun a => f a = b) :=
    fun a ha => mem_biUnion.mpr ⟨f a,(mem_filter.mp ha).2,by simp⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (fun b _ => h b)).trans (by rw [sum_const,smul_eq_mul])

theorem root_fibres (s : Finset I) (h : I → E) (y : E) :
    (univ.filter fun x => roots s h x = y).card ≤ 2^s.card := by
  by_cases he : ∃ w, roots s h w = y
  · obtain ⟨w,hw⟩ := he
    refine le_trans (card_le_card ?_) ((card_image_le (s := s.powerset)
      (f := fun t => w + ∑ j ∈ t, h j)).trans_eq (card_powerset _))
    intro x hx
    have hu : roots s h (x+w) = 0 := by rw [roots_add,hw,(mem_filter.mp hx).2,twice]
    obtain ⟨t,ht,ht'⟩ := prod_eq_zero_iff.mp hu
    refine mem_image.mpr ⟨t,ht,?_⟩
    rw [add_assoc] at ht'
    exact (neg_self _).symm.trans (neg_eq_of_add_eq_zero_left ht')
  push Not at he
  simp [he]

omit [Fintype E] in
theorem square_inj : Function.Injective (fun x : E => x^2) := by
  intro x y he
  change x^2 = y^2 at he
  have hu : (x+y)^2 = 0 := (square_add _ _).trans (by rw [he,twice])
  have ht := neg_eq_of_add_eq_zero_left (sq_eq_zero_iff.mp hu)
  rw [neg_self] at ht
  exact ht.symm

def squared (χ : Mask E) : Mask E where
  toFun x := χ (x^2)
  map_add' x y := by rw [square_add,map_add]
  map_smul' c x := by rcases cases_bit c with rfl|rfl <;> simp

end Arithmetic
