module

public import ArithRandom

/-! The explicit time–space estimate for any nonzero binary output bit
of inversion, in an arbitrary basis. The character estimate is the sole analytic input. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {S T k b : ℕ}

theorem inverse_time (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) {p : (I → F) → F} (hp : DegreeAtMost Four p)
    (P : Ω → Program I F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ Fintype.card I)
    (hq : Fintype.card Q ≤ 2^S) (ht : T ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shiftBits k)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |∑ c, μ c * 𝔼 x, sign (χ (B x)⁻¹)*sign (p x) * out c ((P c).state x T)| ≤
      2*Real.exp (-((2:ℝ)^(2*k)/(8*(k:ℝ)^2))) + 1/Real.sqrt ((2:ℝ)^b) := by
  have he := (program_scale hk hS hn rfl hb).2.1
  have hs : 2^shiftBits k*b ≤ Fintype.card I := by rw [hb,mul_comm]; exact Nat.div_mul_le_self _ _
  exact random_time P out unit (fun x => by simp [abs_mul,abs_sign]) hk hS hn hq ht hb
    (inverse_tests hw B hχ hp he hs rfl) μ hu hμ

end Arithmetic
