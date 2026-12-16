module

public import ArithPowerTime
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Restriction of a complete mixed character sum by an additive Fourier
expansion. Both the analytic bound and the expansion cost remain explicit. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

def character (x : ZMod p) : ℝ := quadraticChar (ZMod p) x
def residue (x : ZMod p) : ℝ := if x = 0 then 1 else character x

theorem residue_abs (x : ZMod p) : |residue x| = 1 := by
  by_cases hx : x = 0
  · simp [residue,hx]
  rcases quadraticChar_dichotomy hx with h|h <;> simp [residue,hx,character,h]

def factors (c : J → ZMod p) (x : ZMod p) := ∏ j, character (x+c j)

/-- Complete mixed character estimate for products of distinct linear factors. -/
def MixedBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (J : Type) [Fintype J] [Nonempty J] (c : J → ZMod p), Function.Injective c →
    ∀ ψ : AddChar (ZMod p) ℂ,
      ‖∑ x : ZMod p, ψ x * (factors c x : ℂ)‖ ≤ (Fintype.card J:ℝ)*Real.sqrt p

/-- An expansion of the cell indicator in additive characters with a prescribed norm budget. -/
def Expansion (s : Finset (ZMod p)) (L : ℝ) : Prop :=
  ∃ (r : ℕ) (u : Fin r → ℂ) (ψ : Fin r → AddChar (ZMod p) ℂ),
    (∑ j, ‖u j‖) ≤ L ∧ ∀ x, (if x ∈ s then (1:ℂ) else 0) = ∑ j, u j * ψ j x

theorem restricted_sum [Nonempty J] (hw : MixedBound p) {s : Finset (ZMod p)} {L : ℝ}
    (hs : Expansion s L) {c : J → ZMod p} (hc : Function.Injective c) :
    |∑ x ∈ s, factors c x| ≤ L*((Fintype.card J:ℝ)*Real.sqrt p) := by
  obtain ⟨r,u,ψ,hu,he⟩ := hs
  have hh : (↑(∑ x ∈ s, factors c x) : ℂ) =
      ∑ j, u j * ∑ x, ψ j x * (factors c x : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,← he,ite_mul,one_mul,zero_mul,← sum_filter]
    simp
  rw [← Real.norm_eq_abs,← Complex.norm_real,hh]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hu (by positivity)))
  rw [sum_mul]
  exact sum_le_sum fun j _ => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hw J c hc (ψ j)) (norm_nonneg _))

end Arithmetic
