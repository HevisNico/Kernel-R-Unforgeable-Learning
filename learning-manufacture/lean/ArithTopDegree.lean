module

public import ArithAverage

/-! The top difference formula includes dependent directions.
An all-zero subset sum makes the terms cancel in disjoint pairs. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open scoped symmDiff
variable {E I : Type} [Field E] [Algebra F E] [DecidableEq I] [Fintype I]

theorem top_degree (χ : Mask E) :
    DegreeAtMost I (fun x => χ (x^(2^Fintype.card I-1))) := by
  intro h
  refine ⟨χ (disc univ h),fun x => ?_⟩
  rw [← map_sum]
  apply congrArg χ
  by_cases hd : disc univ h ≠ 0
  · simpa only [card_univ] using top_difference x hd
  rw [not_ne_iff.mp hd]
  have hh : ¬ ∀ t ∈ (univ : Finset I).powerset, t.Nonempty → (∑ i ∈ t, h i) ≠ 0 :=
    fun hu => hd (disc_nonzero hu)
  push Not at hh
  obtain ⟨t,_,ht,he⟩ := hh
  refine sum_involution (fun u _ => t ∆ u) ?_ ?_ (fun _ _ => mem_powerset.mpr (subset_univ _))
    (fun u _ => by simp)
  · intro u _
    rw [subset_sum,he,zero_sub,neg_self,twice]
  intro u _ _ htu
  have hh' : (t ∆ u) ∆ u = ∅ := by rw [htu]; simp
  exact ht.ne_empty (by simpa using hh')

end Arithmetic
