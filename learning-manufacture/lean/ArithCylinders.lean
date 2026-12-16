module

public import ArithRandomSim
public import Mathlib.Algebra.BigOperators.Field

/-! A finite family of weighted cylinders. Distinct indices may overlap
or even describe identical cylinders. The overlap bound is pointwise. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {C V A : Type} [Fintype C] [DecidableEq C] [AddCommGroup V] [Fintype A]
  {π₀ : ℝ}

structure Cylinders (C V A : Type) [Fintype C] [AddCommGroup V] [Fintype A] (π₀ : ℝ) where
  u : A → V
  inj : Function.Injective u
  member : C → V → Prop
  allowed : C → A → Prop
  freq : ∀ i, prob (allowed i) = π₀
  free : ∀ i a x, allowed i a → (member i (x+u a) ↔ member i x)
  weight : C → ℝ
  unit : ∀ i, |weight i| ≤ 1
  overlap : ℝ
  pos : 0 < overlap
  cap : ∀ x, (∑ i, ind (member i x)) ≤ overlap

namespace Cylinders
variable (D : Cylinders C V A π₀)

def total (x : V) := ∑ i, D.weight i * ind (D.member i x)

def part (b : Bool) (x : V) (i : C) :=
  if D.member i x then (if b then D.weight i else 1)/D.overlap else 0

def piece (b : Bool) (x : V) (a : A) (i : C) := ind (D.allowed i a) * D.part b x i

omit [DecidableEq C] in
theorem part_mass (x : V) :
    ∑ i, D.part true x i * D.part false x i = D.total x / D.overlap^2 := by
  rw [total,sum_div]
  exact sum_congr rfl fun i _ => by by_cases h : D.member i x <;> simp [part,ind,h,sq,div_eq_mul_inv,mul_assoc]

omit [DecidableEq C] in
theorem piece_unit (b : Bool) (x : V) (a : A) :
    ∑ i, |D.piece b x a i| ≤ D.overlap/D.overlap := by
  have hp := D.pos
  refine le_trans ?_ (div_le_div_of_nonneg_right (D.cap x) hp.le)
  rw [sum_div]
  apply sum_le_sum
  intro i _
  by_cases h : D.member i x
  · by_cases g : D.allowed i a
    · have he : |if b then D.weight i else 1| ≤ 1 := by cases b <;> simp [D.unit]
      simpa only [piece,ind,part,h,g,ite_true,one_mul,abs_div,abs_of_pos hp] using
        div_le_div_of_nonneg_right he hp.le
    simp [piece,ind,g,h,hp.le]
  simp [piece,part,ind,h]

omit [DecidableEq C] in
theorem piece_mean (b : Bool) (x : V) (σ : C → F) :
    (𝔼 a, signedSum (D.piece b x a) σ) = π₀ * signedSum (D.part b x) σ := by
  simp only [signedSum,piece,← Exposure.sum_avg,← mul_expect,← expect_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  have he := D.freq i
  rw [prob] at he
  rw [he]
  ring

omit [DecidableEq C] in
theorem common (x : V) (a b : A) (i : C) :
    D.piece true (x+(D.u a+D.u b)) a i * D.piece false (x+(D.u a+D.u b)) b i =
      D.piece true x a i * D.piece false x b i := by
  by_cases h : D.allowed i a
  · by_cases g : D.allowed i b
    · simp only [piece,part,← add_assoc,D.free i b _ g,D.free i a _ h]
    simp [piece,ind,g]
  simp [piece,ind,h]

end Cylinders

end Arithmetic
