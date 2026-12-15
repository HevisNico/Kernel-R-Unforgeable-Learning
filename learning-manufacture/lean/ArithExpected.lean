module

public import ArithStopping

/-! For programs with a stable output once halted, the lower bound is
on elapsed time averaged over both uniform inputs and arbitrary coin laws. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {S k b : ℕ}

theorem power_expected (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0)
    (P : Ω → Program I F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ Fintype.card I)
    (hq : Fintype.card Q ≤ 2^S) (hb : b = Fintype.card I/2^shiftBits k)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (J : Ω → (I → F) → F) (τ : Ω → (I → F) → ℕ)
    (halt : ∀ c x t, τ c x ≤ t → out c ((P c).state x t) = sign (J c x)) :
    (2*success μ (fun x => χ ((B x)^31)) J - 1 - error k b)*(↑(k*Fintype.card I : ℕ):ℝ) ≤
      2*elapsed μ τ := by
  refine clock_transfer μ hu hμ _ J τ _ (fun c x => out c ((P c).state x (k*Fintype.card I)))
    (fun c _ => unit c _) (fun c x => halt c x _) ?_
  have hz : DegreeAtMost Four (fun _ : (I → F) => (0:F)) :=
    fun _ => ⟨0,fun _ => by simp⟩
  simpa only [sign_zero,mul_one] using!
    power_time B hχ hz P out unit hk hS hn hq le_rfl hb μ hu hμ

theorem inverse_expected (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0)
    (P : Ω → Program I F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ Fintype.card I)
    (hq : Fintype.card Q ≤ 2^S) (hb : b = Fintype.card I/2^shiftBits k)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (J : Ω → (I → F) → F) (τ : Ω → (I → F) → ℕ)
    (halt : ∀ c x t, τ c x ≤ t → out c ((P c).state x t) = sign (J c x)) :
    (2*success μ (fun x => χ (B x)⁻¹) J - 1 - error k b)*(↑(k*Fintype.card I : ℕ):ℝ) ≤
      2*elapsed μ τ := by
  refine clock_transfer μ hu hμ _ J τ _ (fun c x => out c ((P c).state x (k*Fintype.card I)))
    (fun c _ => unit c _) (fun c x => halt c x _) ?_
  have hz : DegreeAtMost Four (fun _ : (I → F) => (0:F)) :=
    fun _ => ⟨0,fun _ => by simp⟩
  simpa only [sign_zero,mul_one] using!
    inverse_time hw B hχ hz P out unit hk hS hn hq le_rfl hb μ hu hμ

end Arithmetic
