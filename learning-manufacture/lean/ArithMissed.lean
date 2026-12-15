module

public import ArithDifferences
public import TimeAverage

/-! Counting missed addresses on a fixed path. Each colour change can
affect only the addresses probed in that block. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {J I : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : J → Finset I} {B : ℕ}

theorem missed_change (h : ∀ j, (P j).card ≤ B) (b : Bool) :
    BoundedChanges (B:ℝ) (fun c => ((missed P b c).card:ℝ)) := by
  intro j c
  have he (v w : Bool) :
      ((missed P b (Function.update c j v)).card:ℝ) ≤
        (missed P b (Function.update c j w)).card + (B:ℝ) := by
    have hu : missed P b (Function.update c j v) ⊆
        missed P b (Function.update c j w) ∪ P j := by
      intro i hi
      by_cases hj : i ∈ P j
      · exact mem_union_right _ hj
      refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro k hk
      have hn : k ≠ j := by rintro rfl; exact hj (mem_filter.mp hk).2
      simpa only [Function.update_of_ne hn] using (mem_filter.mp hi).2 k hk
    exact_mod_cast (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (h _) _))
  exact abs_sub_le_iff.mpr ⟨by linarith [he true false],by linarith [he false true]⟩

theorem missed_mean (P : J → Finset I) (b : Bool) :
    (𝔼 c, ((missed P b c).card:ℝ)) = ∑ i, 1/(2:ℝ)^(visits P i).card := by
  have he (c) : ((missed P b c).card:ℝ) = ∑ i, ind (mono (visits P i) b c) := by
    simp [ind,missed]
  simp_rw [he]
  rw [avg_sum _ (fun i c => ind (mono (visits P i) b c))]
  apply sum_congr rfl
  intro i _
  rw [eq_div_iff (by positivity),expect_mul]
  refine Eq.trans ?_ (color_mean (visits P i) (fun _ => b))
  apply expect_congr rfl
  intro c _
  unfold ind mono ProbeBounds.Time.agrees
  split_ifs <;> simp_all

theorem tangent (d k : ℕ) :
    1+((k:ℝ)-d)/2 ≤ (2:ℝ)^k * (1/2^d) := by
  rcases le_or_gt d k with h|h
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    have hh : (a:ℝ)+1 ≤ 2^a := by exact_mod_cast Nat.lt_two_pow_self (n := a)
    rw [pow_add,Nat.cast_add,mul_one_div,mul_div_cancel_left₀ _ (by positivity)]
    linarith
  by_cases he : d = k+1
  · subst d
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  have hh : (k:ℝ)+2 ≤ d := by exact_mod_cast (by omega : k+2 ≤ d)
  exact (show 1+((k:ℝ)-d)/2 ≤ 0 by linarith).trans (by positivity)

end Arithmetic
