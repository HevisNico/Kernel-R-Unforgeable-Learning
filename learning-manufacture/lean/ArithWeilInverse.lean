module

public import ArithInversion
public import ArithWeilSimplePole
public import ArithAdvantage
public import ArithExpected

/-! Inversion in any binary basis with nontrivial output mask. The estimates cover bounded and expected running time. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


section
open Exposure
open ProbeBounds.Time
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {S T k b : ℕ}

theorem inverse_time (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) {p : (I → F) → F} (hp : DegreeAtMost Four p)
    (P : Ω → Program I F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ Fintype.card I)
    (hq : Fintype.card Q ≤ 2^S) (ht : T ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shiftBits k)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |∑ c, μ c * 𝔼 x, sign (χ (B x)⁻¹)*sign (p x) * out c ((P c).state x T)| ≤
      2*Real.exp (-((2:ℝ)^(2*k)/(8*(k:ℝ)^2))) + 1/Real.sqrt ((2:ℝ)^b) :=
  Arithmetic.inverse_time (simple_pole_bound E) B hχ hp P out unit hk hS hn hq ht hb μ hu hμ

end

section
open Exposure
open ProbeBounds.Time
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {S T : ℕ}

theorem inverse_lower (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) {p : (I → F) → F} (hp : DegreeAtMost Four p)
    (P : Ω → Program I F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hS : 0 < S) (hq : Fintype.card Q ≤ 2^S)
    (hk : 129 ≤ multiplier (Fintype.card I) S)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 17/(multiplier (Fintype.card I) S:ℝ) <
      |∑ c, μ c * 𝔼 x, sign (χ (B x)⁻¹)*sign (p x) * out c ((P c).state x T)|) :
    Fintype.card I * Nat.log 2 (Fintype.card I/S) < 140*T :=
  Arithmetic.inverse_lower (simple_pole_bound E) B hχ hp P out unit hS hq hk μ hu hμ ha

end

section
open Exposure
open ProbeBounds.Time
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {S k b : ℕ}

theorem inverse_expected (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0)
    (P : Ω → Program I F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ Fintype.card I)
    (hq : Fintype.card Q ≤ 2^S) (hb : b = Fintype.card I/2^shiftBits k)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (J : Ω → (I → F) → F) (τ : Ω → (I → F) → ℕ)
    (halt : ∀ c x t, τ c x ≤ t → out c ((P c).state x t) = sign (J c x)) :
    (2*success μ (fun x => χ (B x)⁻¹) J - 1 - error k b)*(↑(k*Fintype.card I : ℕ):ℝ) ≤
      2*elapsed μ τ :=
  Arithmetic.inverse_expected (simple_pole_bound E) B hχ P out unit hk hS hn hq hb μ hu hμ J τ halt

end

end Arithmetic.Weil
