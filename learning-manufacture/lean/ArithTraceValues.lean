module

public import ArithTraceDenominator

/-! Away from the poles, the cleared numerator divided by the common
denominator evaluates to the specified sum of reciprocals. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K J : Type} [Field K] [DecidableEq J] {s : Finset J} {v c : J → K} {i : J}

theorem rational (c : J → K) {x : K} (hx : ∀ j ∈ s, x+v j ≠ 0) :
    (denom s v).eval x ≠ 0 ∧
    (top s v c).eval x / (denom s v).eval x = ∑ j ∈ s, c j*(x+v j)⁻¹ := by
  have he : (denom s v).eval x ≠ 0 := by
    simp only [denom,eval_prod,Polynomial.eval_add,eval_X,eval_C]
    exact prod_ne_zero_iff.mpr hx
  refine ⟨he,(div_eq_iff he).mpr ?_⟩
  rw [top,eval_finsetSum,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [split_denom hj,eval_mul,eval_C,eval_mul,Polynomial.eval_add,eval_X,eval_C]
  have := hx j hj
  field_simp

variable [Fintype K] [Algebra F K]

theorem class_bound (hi : i ∈ s) (hv : Set.InjOn v s) (hz : v i = 0)
    (hc : c i ≠ 0) (b : F) :
    2*((univ.filter fun x => (∀ j ∈ s, x+v j ≠ 0) ∧
      Algebra.trace F K (∑ j ∈ s, c j*(x+v j)⁻¹) = b).card:ℝ) ≤
      Fintype.card K + 66*s.card*Real.sqrt (Fintype.card K) := by
  obtain ⟨he,hg,hf⟩ := pole hi hv hz hc
  have hh := denom_degree s v
  rw [he] at hh
  refine count_bound (card_pos.mpr ⟨i,hi⟩) (top_degree s v c) hh hf hg b _ ?_
  intro x hx
  obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
  obtain ⟨hn,hu⟩ := rational c ha
  rw [← he,hu]
  exact ⟨hn,hb⟩

end BinarySum

end Arithmetic
