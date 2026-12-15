module

public import ArithMixed

/-! Keep the square-at-zero convention. A product differs from the
ordinary quadratic character on at most one residue per factor. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

def signedFactors (c : J → ZMod p) (x : ZMod p) := ∏ j, residue (x+c j)

theorem zero_cost (c : J → ZMod p) (x : ZMod p) :
    |signedFactors c x - factors c x| ≤
      if x ∈ univ.image (fun j => -c j) then (1:ℝ) else 0 := by
  split
  next h =>
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have hz : factors c (-c j) = 0 := by
      exact prod_eq_zero (mem_univ j) (by simp [character])
    rw [hz,sub_zero,signedFactors,abs_prod]
    simp [residue_abs]
  next h =>
    have hn (i) : x+c i ≠ 0 := fun he => h (mem_image.mpr
      ⟨i,mem_univ _,(eq_neg_of_add_eq_zero_left he).symm⟩)
    simp only [signedFactors,factors,residue,ite_eq_right (hn _),sub_self,abs_zero,le_refl]

theorem restricted_residue [Nonempty J] (hw : MixedBound p) {s : Finset (ZMod p)} {L : ℝ}
    (hs : Expansion s L) {c : J → ZMod p} (hc : Function.Injective c) :
    |∑ x ∈ s, signedFactors c x| ≤
      L*((Fintype.card J:ℝ)*Real.sqrt p)+Fintype.card J := by
  let t := univ.image fun j => -c j
  have he : |(∑ x ∈ s, signedFactors c x) - ∑ x ∈ s, factors c x| ≤ (Fintype.card J:ℝ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => zero_cost c x).trans ?_)
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show (s.filter fun x => x ∈ t).card ≤ Fintype.card J from
      (card_le_card fun _ h => (mem_filter.mp h).2).trans (card_image_le.trans card_univ.le))
  have hb := restricted_sum hw hs hc
  rw [abs_le] at he hb ⊢
  constructor <;> linarith

end Arithmetic
