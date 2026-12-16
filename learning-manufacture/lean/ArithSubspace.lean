module

public import ArithInversion
public import Mathlib.Data.Finset.SymmDiff

/-! Binary subspace products. Adding one generator transforms the product
L into L times a translate of L, preserving additivity. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open scoped symmDiff
variable {E I : Type} [Field E] [Algebra F E] [DecidableEq I]

theorem twice (x : E) : x+x = 0 := by
  simpa only [add_smul,one_smul,zero_smul] using congrArg (fun c : F => c • x) (double_zero 1)

theorem neg_self (x : E) : -x = x := neg_eq_of_add_eq_zero_left (twice x)

theorem square_add (x y : E) : (x+y)^2 = x^2+y^2 := by
  have he : (2:E) = 0 := by simpa only [one_add_one_eq_two] using (twice (1:E))
  rw [add_sq,he,zero_mul,zero_mul,add_zero]

def roots (s : Finset I) (h : I → E) (x : E) :=
  ∏ t ∈ s.powerset, (x + ∑ j ∈ t, h j)

def disc (s : Finset I) (h : I → E) :=
  ∏ t ∈ s.powerset, if t = ∅ then 1 else ∑ j ∈ t, h j

omit [Algebra F E] in
theorem roots_insert {s : Finset I} {i : I} (hi : i ∉ s) (h : I → E) (x : E) :
    roots (insert i s) h x = roots s h x * roots s h (x+h i) := by
  rw [roots,prod_powerset_insert hi]
  congr 1
  apply prod_congr rfl
  intro t ht
  rw [sum_insert (show i ∉ t from fun e => hi (mem_powerset.mp ht e)),add_assoc]

omit [Algebra F E] in
theorem disc_insert {s : Finset I} {i : I} (hi : i ∉ s) (h : I → E) :
    disc (insert i s) h = disc s h * roots s h (h i) := by
  rw [disc,prod_powerset_insert hi]
  congr 1
  apply prod_congr rfl
  intro t ht
  simp [sum_insert (show i ∉ t from fun e => hi (mem_powerset.mp ht e))]

theorem roots_add (s : Finset I) (h : I → E) (x y : E) :
    roots s h (x+y) = roots s h x + roots s h y := by
  induction s using Finset.induction_on generalizing x y with
  | empty => simp [roots]
  | insert i s hi ih =>
    simp only [roots_insert hi,ih]
    simp only [mul_add,← sq,square_add,add_mul]
    ring

theorem subset_sum (s t : Finset I) (h : I → E) :
    ∑ i ∈ s ∆ t, h i = (∑ i ∈ s, h i) - ∑ i ∈ t, h i := by
  have h₁ := sum_sdiff (s₁ := s ∩ t) (s₂ := s) inter_subset_left (f := h)
  have h₂ := sum_sdiff (s₁ := s ∩ t) (s₂ := t) inter_subset_right (f := h)
  rw [show s \ (s ∩ t) = s \ t by ext; simp] at h₁
  rw [show t \ (s ∩ t) = t \ s by ext; simp] at h₂
  rw [show s ∆ t = (s \ t) ∪ (t \ s) by ext; simp [mem_symmDiff],
    sum_union (by simp [disjoint_left]; tauto),← h₁,← h₂,add_sub_add_right_eq_sub,
    sub_eq_add_neg,neg_self]

end Arithmetic
