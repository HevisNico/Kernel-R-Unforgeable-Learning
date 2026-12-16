module

public import ArithTraceTests
public import ArithTrialLower

/-! The elementary trace bound covers every adaptive polynomial
slot without charging the previous replies to working space. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
open Interleaved
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {a T T₀ S M : ℕ}

theorem interleaved_lower (B : (I → F) ≃ₗ[F] E) {χ : Mask E} (hχ : χ ≠ 0)
    (D : Ω → Interleaved I Q) (out : Ω → Q × Tape Q T a → ℝ)
    (unit : ∀ c s, |out c s| ≤ 1) (hS : 0 < Interleaved.budget (Fintype.card I) S a)
    (hM : M = multiplier (Fintype.card I) (Interleaved.budget (Fintype.card I) S a)) (hm : 130 ≤ M)
    (hq : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).paid a T x ≤ T₀)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 17/((M-1 : ℕ):ℝ) <
      |∑ c, μ c * 𝔼 x, sign (χ (B x)⁻¹) * out c ((D c).run a T x)|) :
    Fintype.card I * Nat.log 2 (Fintype.card I/Interleaved.budget (Fintype.card I) S a) < 280*T₀ := by
  refine Interleaved.lower (f := fun x => sign (χ (B x)⁻¹)) D out unit
    (fun x => by simp [abs_sign]) hS hM hm hq ht ?_ μ hu hμ ha
  intro k b hb hs p hp
  exact inverse_tests B hχ hp hb hs rfl

end BinarySum

end Arithmetic
