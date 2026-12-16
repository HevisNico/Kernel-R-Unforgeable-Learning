module

public import ArithTraceValues

/-! Restoring the excluded points adds at most the number of poles
to each class. This includes the convention that zero inverts to zero. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K J : Type} [Field K] [Fintype K] [Algebra F K] {s : Finset J} {v c : J → K} {i : J}

theorem restore_class (hi : i ∈ s) (hv : Set.InjOn v s) (hz : v i = 0)
    (hc : c i ≠ 0) (b : F) :
    2*((univ.filter fun x => Algebra.trace F K (∑ j ∈ s, c j*(x+v j)⁻¹) = b).card:ℝ) ≤
      Fintype.card K + 66*s.card*Real.sqrt (Fintype.card K) + 2*s.card := by
  let f := fun x => Algebra.trace F K (∑ j ∈ s, c j*(x+v j)⁻¹)
  let A := univ.filter (fun x => f x = b)
  let B := univ.filter (fun x => (∀ j ∈ s, x+v j ≠ 0) ∧ f x = b)
  let C := s.image (fun j => -v j)
  have he : A ⊆ B ∪ C := by
    intro x hx
    by_cases h : ∀ j ∈ s, x+v j ≠ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,(mem_filter.mp hx).2⟩)
    push Not at h
    obtain ⟨j,hj,hxj⟩ := h
    exact mem_union_right _ (mem_image.mpr ⟨j,hj,(eq_neg_of_add_eq_zero_left hxj).symm⟩)
  have hl : (A.card:ℝ) ≤ B.card + (s.card:ℝ) := by
    exact_mod_cast (card_le_card he).trans ((card_union_le B C).trans
      (Nat.add_le_add_left card_image_le _))
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_add]
  exact add_le_add_left (class_bound hi hv hz hc b) _

omit [Field K] [Algebra F K] in
theorem sign_count (f : K → F) (b : F) :
    sign b * ∑ x, sign (f x) =
      2*((univ.filter fun x => f x = b).card:ℝ) - Fintype.card K := by
  have he (x) : sign b * sign (f x) = (if f x = b then (2:ℝ) else 0)-1 := by
    rcases cases_bit b with hb|hb <;> rcases cases_bit (f x) with hx|hx <;>
      norm_num [hb,hx,sign]
  rw [mul_sum]
  simp_rw [he]
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_comm]

end BinarySum

end Arithmetic
