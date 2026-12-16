module

public import ArithTrialLower

/-! The projected thirty-first power has an unconditional paid-time
lower bound in the interleaved model. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {a T T₀ S M : ℕ}

theorem power_lower (B : (I → F) ≃ₗ[F] E) {χ : Mask E} (hχ : χ ≠ 0)
    (D : Ω → Interleaved I Q) (out : Ω → Q × Tape Q T a → ℝ)
    (unit : ∀ c s, |out c s| ≤ 1) (hS : 0 < budget (Fintype.card I) S a)
    (hM : M = multiplier (Fintype.card I) (budget (Fintype.card I) S a)) (hm : 130 ≤ M)
    (hq : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).paid a T x ≤ T₀)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 17/((M-1 : ℕ):ℝ) <
      |∑ c, μ c * 𝔼 x, sign (χ ((B x)^31)) * out c ((D c).run a T x)|) :
    Fintype.card I * Nat.log 2 (Fintype.card I/budget (Fintype.card I) S a) < 280*T₀ := by
  refine lower (f := fun x => sign (χ ((B x)^31))) D out unit
    (fun x => by simp [abs_sign]) hS hM hm hq ht ?_ μ hu hμ ha
  intro k b hb hs p hp
  have hc : Fintype.card (ProbeBounds.Panel I b) = (Fintype.card I).choose b := by
    simp only [ProbeBounds.Panel,Fintype.card_coe,card_powersetCard,card_univ]
  have hl := (Nat.le_mul_of_pos_left b (Nat.two_pow_pos _)).trans hs
  have : Nonempty (ProbeBounds.Panel I b) := Fintype.card_pos_iff.mp (hc.symm ▸ Nat.choose_pos hl)
  exact averaged_dyadic (((power31 hχ).coordinates B).twist hp) hb hs rfl

end Interleaved

end Arithmetic
