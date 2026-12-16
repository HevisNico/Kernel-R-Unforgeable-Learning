module

public import ArithEpochLower
public import ArithEpochPower

/-! Projected inversion remains hard under adaptive changes of basis,
conditional on the same simple-pole estimate as the one-epoch proof. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {e T S k U : ℕ}

theorem inverse_lower (hw : SimplePoleBound E) {χ : Mask E} (hχ : χ ≠ 0)
    (D : Ω → Epochs I E Q e T) (out : Ω → History Q e T → ℝ)
    (unit : ∀ c y, |out c y| ≤ 1) (he : 0 < e)
    (hs : 0 < S) (hk : k = parameter e (Fintype.card I) S) (hl : threshold e ≤ k)
    (hq : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).elapsed x ≤ U)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : e*(17/(k:ℝ)) <
      |∑ c, μ c * 𝔼 x, sign (χ x⁻¹) * out c ((D c).run x)|) :
    Fintype.card I * Nat.log 2 (Fintype.card I/S) < 2*slope e*U := by
  refine lower (f := fun x => sign (χ x⁻¹)) D out unit
    (fun x => by simp [abs_sign]) he hs hk hl hq ht ?_ μ hu hμ ha
  intro b hb hi
  have hn : Nonempty Ω := by
    by_contra! h
    simp at hμ
  obtain ⟨c⟩ := hn
  let B := ((D c).stage ((D c).run 0) ⟨0,he⟩).basis
  have hc : Fintype.card E = 2^Fintype.card I := by
    rw [← Fintype.card_congr B.toEquiv,Fintype.card_fun,ZMod.card]
  exact inverse_cubes hw hχ hc he hb hi rfl

end Epochs

end Arithmetic
