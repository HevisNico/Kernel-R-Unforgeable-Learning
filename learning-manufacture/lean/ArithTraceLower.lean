module

public import ArithTraceTime
public import ArithAdvantage

/-! The projected inverse needs logarithmic time per input bit at fixed advantage. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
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
    Fintype.card I * Nat.log 2 (Fintype.card I/S) < 140*T := by
  refine (time_lower (T := T) hk hS ha ?_).2
  intro k b h hn ht hb
  exact inverse_time B hχ hp P out unit h hS hn hq ht hb μ hu hμ

end BinarySum

end Arithmetic
