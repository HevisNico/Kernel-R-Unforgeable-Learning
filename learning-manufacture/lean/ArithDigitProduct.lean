module

public import ArithGrid

/-! Split the Fourier transform on a digit cell into one factor per bit.
Fixed positions contribute phases of unit modulus. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p n : ℕ} [Fact p.Prime]

def digit (p : ℕ) [Fact p.Prime] (r i : ℕ) (z : F) : ℂ :=
  if z = 0 then 1 else tone p r i

def compatible (s : Finset (Fin n)) (u : ↥s → F) (i : Fin n) (z : F) :=
  ∀ hi : i ∈ s, u ⟨i,hi⟩ = z

def component (p : ℕ) [Fact p.Prime] (r : ℕ) (s : Finset (Fin n))
    (u : ↥s → F) (i : Fin n) (z : F) :=
  if compatible s u i z then digit p r i.val z else 0

theorem char_prod {J : Type} (s : Finset J) (w : J → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, w i) = ∏ i ∈ s, ZMod.stdAddChar (w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

theorem component_prod (r : ℕ) (s : Finset (Fin n)) (u : ↥s → F) (x : Fin n → F) :
    (∏ i, component p r s u i (x i)) =
      if readDigits s x = u then ZMod.stdAddChar (encode p x * (r:ZMod p)) else 0 := by
  by_cases h : readDigits s x = u
  · rw [ite_eq_left h,encode_sum,sum_mul,char_prod]
    apply prod_congr rfl
    intro i _
    have hi : compatible s u i (x i) := fun he => (congrFun h ⟨i,he⟩).symm
    rw [component,ite_eq_left hi]
    by_cases hz : x i = 0 <;> simp [digit,tone,hz]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hh : ¬ compatible s u i.val (x i.val) := fun e => hi (e i.property).symm
  exact prod_eq_zero (mem_univ i.val) (by rw [component,ite_eq_right hh])

theorem coefficient_prod (hp : 2^n < p) (r : ℕ) (s : Finset (Fin n)) (u : ↥s → F) :
    coefficients ((cell s u).image (encode p)) (-(r : ZMod p)) =
      (p:ℂ)⁻¹ * ∏ i, ∑ z, component p r s u i z := by
  rw [coefficients,ZMod.dft_apply]
  simp only [mul_neg,neg_neg,smul_eq_mul,mul_ite,mul_one,mul_zero,← sum_filter,
    filter_mem_eq_inter,univ_inter]
  rw [sum_image (encode_injective hp).injOn,Fintype.prod_sum (κ := fun _ : Fin n => F)]
  simp only [component_prod,← sum_filter,cell]

theorem component_norm (r : ℕ) (s : Finset (Fin n)) (u : ↥s → F) (i : Fin n) :
    ‖∑ z, component p r s u i z‖ =
      if i ∈ s then 1 else amplitude p r i.val := by
  by_cases h : i ∈ s
  · rw [ite_eq_left h,sum_eq_single (u ⟨i,h⟩)]
    · have he : compatible s u i (u ⟨i,h⟩) := fun _ => rfl
      rw [component,ite_eq_left he,digit]
      split
      · exact norm_one
      exact tone_unit _ _
    · intro z _ hz
      exact ite_eq_right (show ¬ compatible s u i z from fun he => hz (he h).symm)
    simp
  rw [ite_eq_right h,← bit.sum_comp (component p r s u i),Fintype.sum_bool]
  simp [component,compatible,h,digit,bit,amplitude,add_comm]

end Arithmetic
