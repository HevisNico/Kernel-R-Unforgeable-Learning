module

public import ArithSparseDigits
public import Mathlib.Analysis.Fourier.ZMod

/-! Construct the character expansion from the normalized discrete Fourier
transform. The remaining digit estimate is a numerical norm inequality. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p n b : ℕ} [Fact p.Prime] {L : ℝ}

def coefficients (s : Finset (ZMod p)) (r : ZMod p) :=
  (p:ℂ)⁻¹ * ZMod.dft (fun x => if x ∈ s then (1:ℂ) else 0) r

theorem fourier_expansion (s : Finset (ZMod p))
    (h : (∑ r, ‖coefficients s r‖) ≤ L) : Expansion s L := by
  let e := (Fintype.equivFin (ZMod p)).symm
  let f := fun x => if x ∈ s then (1:ℂ) else 0
  refine ⟨_,fun j => coefficients s (e j),fun j => ZMod.stdAddChar.mulShift (e j),?_,?_⟩
  · exact (e.sum_comp (fun r => ‖coefficients s r‖)).le.trans h
  intro x
  have hh := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply,smul_eq_mul,mul_sum] at hh
  refine hh.symm.trans ((e.sum_comp (fun r => (p:ℂ)⁻¹ *
    (ZMod.stdAddChar (r*x) • ZMod.dft f r))).symm.trans ?_)
  apply sum_congr rfl
  intro i _
  rw [AddChar.mulShift_apply,smul_eq_mul]
  change _ = (p:ℂ)⁻¹ * ZMod.dft f (e i) * ZMod.stdAddChar (e i*x)
  ring

theorem digit_budget
    (h : ∀ s : Finset (Fin n), s.card ≤ 8*b → ∀ u : ↥s → F,
      (∑ r, ‖coefficients ((cell s u).image (encode p)) r‖) ≤ L) :
    DigitBudget p n b L := fun s hs u => fourier_expansion _ (h s hs u)

end Arithmetic
