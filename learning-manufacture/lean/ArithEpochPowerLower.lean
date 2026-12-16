module

public import ArithEpochLower
public import ArithEpochPower

/-! The power 2^(4e+1)−1 requires logarithmic time per input bit
at fixed advantage for any fixed positive number e of adaptive epochs. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {e T S k U : ℕ}

theorem power_lower {χ : Mask E} (hχ : χ ≠ 0)
    (D : Ω → Epochs I E Q e T) (out : Ω → History Q e T → ℝ)
    (unit : ∀ c y, |out c y| ≤ 1) (he : 0 < e)
    (hs : 0 < S) (hk : k = parameter e (Fintype.card I) S) (hl : threshold e ≤ k)
    (hq : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).elapsed x ≤ U)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : e*(17/(k:ℝ)) <
      |∑ c, μ c * 𝔼 x, sign (χ (x^(2^(4*e+1)-1))) * out c ((D c).run x)|) :
    Fintype.card I * Nat.log 2 (Fintype.card I/S) < 2*slope e*U := by
  refine lower (f := fun x => sign (χ (x^(2^(4*e+1)-1)))) D out unit
    (fun x => by simp [abs_sign]) he hs hk hl hq ht ?_ μ hu hμ ha
  intro b hb hi
  exact power_cubes hχ he hb hi rfl

end Epochs

end Arithmetic
