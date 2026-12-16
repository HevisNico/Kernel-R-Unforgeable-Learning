module

public import ArithDiscriminant

/-! Adding the final translation once more detects a nonzero character
and forces cancellation. The extra slot is represented by the new element of an option type. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {E I : Type} [Field E] [Algebra F E] [DecidableEq I]

def powerSum (s : Finset I) (h : I → E) (x : E) :=
  ∑ t ∈ s.powerset, (x + ∑ j ∈ t, h j)^(2^(s.card+1)-1)

theorem final_difference (s : Finset I) (h : I → E) (x z : E)
    (hd : disc s h * roots s h z ≠ 0) :
    powerSum s h x + powerSum s h (x+z) = disc s h * roots s h z := by
  let g : Option I → E := fun i => i.elim z h
  let a := s.image some
  have hn : none ∉ a := by simp [a]
  have hi : Function.Injective (fun t : Finset I => t.image some) :=
    fun _ _ he => (image_inj (Option.some_injective I)).mp he
  have he (t : Finset I) : ∑ j ∈ t.image some, g j = ∑ j ∈ t, h j := by
    rw [sum_image (Option.some_injective I).injOn]; rfl
  have hc : a.card = s.card := card_image_of_injective _ (Option.some_injective I)
  have hu : disc (insert none a) g = disc s h * roots s h z := by
    rw [disc_insert hn]
    simp only [disc,roots,a,powerset_image,prod_image hi.injOn,he,image_eq_empty]
    rfl
  have hh := top_difference x (show disc (insert none a) g ≠ 0 by rwa [hu])
  rw [hu,card_insert_of_notMem hn,hc,sum_powerset_insert hn] at hh
  refine Eq.trans ?_ hh
  unfold powerSum
  rw [show a.powerset = s.powerset.image (fun t => t.image some) from powerset_image,
    sum_image hi.injOn,sum_image hi.injOn]
  congr 1
  · simp_rw [he]
  apply sum_congr rfl
  intro t _
  rw [sum_insert (by simp),he,add_assoc]
  rfl

end Arithmetic
