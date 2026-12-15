module

public import ArithFourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A chord estimate for the standard additive character. The distance is
measured from the nearer endpoint of the unit interval. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Real
variable {p : ℕ} [Fact p.Prime]

def tone (p : ℕ) [Fact p.Prime] (r i : ℕ) :=
  ZMod.stdAddChar (↑(2^i*r : ℕ) : ZMod p)

theorem tone_unit (r i : ℕ) : ‖tone p r i‖ = 1 := by
  rw [tone,ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem tone_double (r i : ℕ) : tone p r (i+1) = tone p r i ^ 2 := by
  unfold tone
  rw [pow_succ',mul_assoc,two_mul,Nat.cast_add,AddChar.map_add_eq_mul,sq]

theorem chord (x : ZMod p) :
    4 * min ((x.val:ℝ)/p) (1-(x.val:ℝ)/p) ≤ ‖1-ZMod.stdAddChar x‖ := by
  let t := (x.val:ℝ)/p
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1 := by
    unfold t
    rw [div_le_one (by exact_mod_cast (Fact.out : p.Prime).pos : (0:ℝ) < p)]
    exact_mod_cast (ZMod.val_lt x).le
  have hl (u : ℝ) (h : 0 ≤ u) (h' : u ≤ 1/2) : 2*u ≤ sin (π*u) := by
    have hh := Real.mul_le_sin (show 0 ≤ π*u by positivity)
      (by nlinarith [Real.pi_pos] : π*u ≤ π/2)
    rwa [show 2/π*(π*u) = 2*u by field_simp] at hh
  have he : 2*min t (1-t) ≤ sin (π*t) := by
    rcases le_total t (1-t) with h|h
    · rw [min_eq_left h]
      exact hl t ht (by linarith)
    rw [min_eq_right h,← Real.sin_pi_sub (π*t),show π-π*t = π*(1-t) by ring]
    exact hl _ (by linarith) (by linarith)
  have hc : ‖1-ZMod.stdAddChar x‖^2 = (2*sin (π*t))^2 := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
      ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,Complex.conj_re,ZMod.toCircle_eq_circleExp,
      Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
    rw [show 2*π*((x.val:ℝ)/p) = 2*(π*t) by unfold t; ring,Real.cos_two_mul_eq_one_sub]
    ring
  change 4*min t (1-t) ≤ _
  refine le_trans (show 4*min t (1-t) ≤ 2*sin (π*t) by linarith only [he]) ?_
  exact le_of_sq_le_sq hc.ge (norm_nonneg _)

end Arithmetic
