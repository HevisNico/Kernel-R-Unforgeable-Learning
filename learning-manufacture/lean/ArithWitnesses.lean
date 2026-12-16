module

public import ArithPaths

/-! A good colouring covers the chosen accepting path. Conversely the two
sides concatenate using their common record, even when either side overlaps. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {I : Type} [Fintype I] [DecidableEq I] {r B m a : ℕ}

namespace BlockPaths

variable (D : BlockPaths I r B a) (c : Fin r → Bool)

def recorded (m : ℕ) (x : I → F) := ∀ b, ∃ s, D.side c b m s x

def count (m : ℕ) (b : Bool) (x : I → F) := ∑ s, ind (D.side c b m s x)

theorem covered (x : I → F) (s : Fin r → Finset I) (hs : ∀ j, s j ∈ D.supports j x)
    (hk : keep s m c) : D.recorded c m x := by
  intro b
  let t := fun j => if c j = b then (∅ : Finset I) else s j
  have he : missed s b c ⊆ missed t b c := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
    by_cases h : c j = b
    · exact h
    exact (mem_filter.mp hi).2 j (mem_filter.mpr
      ⟨mem_univ _,by simpa only [t,ite_eq_right h] using (mem_filter.mp hj).2⟩)
  refine ⟨t,le_trans ?_ (card_le_card he),fun j => ?_⟩
  · cases b
    · exact hk.2
    exact hk.1
  by_cases h : c j = b <;> simp [choices,t,h,hs]

theorem sound (x : I → F) (h : D.recorded c m x) : D.accepts x := by
  choose t ht using h
  refine ⟨fun j => t (!(c j)) j,fun j => ?_⟩
  have he := (ht (!(c j))).2 j
  simpa only [choices,ite_eq_right (show c j ≠ !(c j) by cases c j <;> decide)] using he

theorem count_ge (x : I → F) (h : D.recorded c m x) (b : Bool) : 1 ≤ D.count c m b x := by
  obtain ⟨s,hs⟩ := h b
  exact (show (1:ℝ) = ind (D.side c b m s x) by simp [ind,hs]).le.trans
    (single_le_sum (f := fun z => ind (D.side c b m z x))
      (fun _ _ => indicator_nonneg _) (mem_univ s))

theorem dominates {f : (I → F) → ℝ} (hf : ∀ x, D.accepts x → f x = 1) (x : I → F) :
    ind (D.recorded c m x) ≤ f x * ∏ b, D.count c m b x := by
  by_cases h : D.recorded c m x
  · rw [hf x (D.sound c x h),one_mul,show ind (D.recorded c m x) = 1 by simp [ind,h]]
    exact one_le_prod₀ (fun b _ => D.count_ge c x h b)
  rw [show ind (D.recorded c m x) = 0 by simp [ind,h]]
  unfold recorded at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  rw [prod_eq_zero (mem_univ b) (show D.count c m b x = 0 by simp [count,ind,hb]),mul_zero]

end BlockPaths

end Arithmetic
