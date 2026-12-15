module

public import ArithPowerPrice

/-! Specialize the support-sensitive estimate to the thirty-first power.
The correlation and positive-density inputs are both proved in the binary field. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E]
  {S T l : ℕ} {f : (I → F) → ℝ}

theorem certificate_lower (D : Recognizes f S T l)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hk : 129 ≤ multiplier (Fintype.card I) (S+1+4*l))
    (hc : ∀ k b, 129 ≤ k → 0 < b → 2^shiftBits k*b ≤ Fintype.card I →
      Tests (Fintype.card I/2^(k+1)) f (1/2^b) ∧ CubePrice (Fintype.card I/2^(k+1)) b f) :
    Fintype.card I * Nat.log 2 (Fintype.card I/(S+1+4*l)) < 140*T := by
  refine support_lower D ?_ hk (fun k b h hb hs => (hc k b h hb hs).2)
  let k := multiplier (Fintype.card I) (S+1+4*l)
  let b := Fintype.card I/2^shiftBits k
  have hn := multiplier_scale hk (by omega)
  have he := (program_scale hk (by omega : 0 < S+1+4*l) hn rfl
    (rfl : b = Fintype.card I/2^shiftBits k)).2.1
  have hs : 2^shiftBits k*b ≤ Fintype.card I := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  exact density_of_tests hf (hc k b hk he hs).1 (Nat.div_le_self _ _) he

theorem power_support (B : (I → F) ≃ₗ[F] E) {χ : Mask E} (hχ : χ ≠ 0)
    (D : Recognizes (fun x => sign (χ ((B x)^31))) S T l)
    (hk : 129 ≤ multiplier (Fintype.card I) (S+1+4*l)) :
    Fintype.card I * Nat.log 2 (Fintype.card I/(S+1+4*l)) < 140*T := by
  refine certificate_lower D (fun _ => by unfold sign; split <;> simp) hk ?_
  intro k b _ hb hs
  have hn : Fintype.card (Panel I b) = (Fintype.card I).choose b := by
    simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ]
  have hl := (Nat.le_mul_of_pos_left b (by positivity : 0 < 2^shiftBits k)).trans hs
  have : Nonempty (Panel I b) := Fintype.card_pos_iff.mp (hn.symm ▸ Nat.choose_pos hl)
  exact ⟨averaged_dyadic ((power31 hχ).coordinates B) hb hs rfl,
    power_price ((power31 hχ).coordinates B) hb hs rfl⟩

end Arithmetic
