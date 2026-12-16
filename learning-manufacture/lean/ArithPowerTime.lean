module

public import ArithAverageTests

/-! Unconditional form of the arithmetic randomized lower bound for any
nonzero binary linear output of the thirty-first power in an arbitrary basis. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {S T k b : ℕ}

theorem power_time (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) {p : (I → F) → F} (hp : DegreeAtMost Four p)
    (P : Ω → Program I F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ Fintype.card I)
    (hq : Fintype.card Q ≤ 2^S) (ht : T ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shiftBits k)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |∑ c, μ c * 𝔼 x, sign (χ ((B x)^31))*sign (p x) * out c ((P c).state x T)| ≤
      2*Real.exp (-((2:ℝ)^(2*k)/(8*(k:ℝ)^2))) + 1/Real.sqrt ((2:ℝ)^b) := by
  have he := (program_scale hk hS hn rfl hb).2.1
  have hs : 2^shiftBits k*b ≤ Fintype.card I := by rw [hb,mul_comm]; exact Nat.div_mul_le_self _ _
  have hc : Fintype.card (ProbeBounds.Panel I b) = (Fintype.card I).choose b := by
    simp only [ProbeBounds.Panel,Fintype.card_coe,card_powersetCard,card_univ]
  have hl : b ≤ Fintype.card I := by rw [hb]; exact Nat.div_le_self _ _
  have : Nonempty (ProbeBounds.Panel I b) := Fintype.card_pos_iff.mp (hc.symm ▸ Nat.choose_pos hl)
  exact random_time P out unit (fun x => by simp [abs_mul,abs_sign]) hk hS hn hq ht hb
    (averaged_dyadic (((power31 hχ).coordinates B).twist hp) he hs rfl) μ hu hμ

end Arithmetic
