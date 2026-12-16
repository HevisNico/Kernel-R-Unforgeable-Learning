module

public import ArithTraceParity
public import ArithLower

/-! The binary trace estimate applies to every independent cube
with any positive or zero number of directions. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] [Fintype K] [Algebra F K]

theorem cancels (I : Type) [Fintype I] [DecidableEq I] {χ : Mask K} (hχ : χ ≠ 0) :
    Cancels I (fun x => sign (χ x⁻¹)) (beta (Fintype.card K) (64*2^Fintype.card I)) := by
  refine ⟨fun _ => (abs_sign _).le,?_⟩
  intro h hh
  have he := parity (univ : Finset I).powerset (fun t => ∑ i ∈ t, h i)
    (fun _ => χ) (by simp) (distinct hh).injOn (fun _ _ => hχ)
  simpa only [cube,sign_sum,card_powerset,card_univ] using he

theorem dyadic_room {n b k : ℕ} (hb : 0 < b) (hs : 2^shiftBits k*b ≤ n) :
    beta (2^n) (64*2^4) ≤ 1/(2:ℝ)^saving k b := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply beta_bound (b := 12) (by decide)
  have he : 2*(64*k+236) ≤ 2^shiftBits k := by
    refine le_trans ?_ (square_le_power (show 4 ≤ shiftBits k by unfold shiftBits; omega))
    unfold shiftBits
    nlinarith
  have hh := (Nat.mul_le_mul_right b he).trans hs
  unfold saving
  ring_nf at hh ⊢
  omega

end BinarySum

end Arithmetic
