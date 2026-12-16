module

public import ArithTopDegree

/-! Every nonzero binary linear output of the thirty-first power
has degree exactly five above dimension eight in any binary basis.
A fourth-degree phase would contradict the averaged cube estimate. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {E W : Type} [Field E] [Fintype E] [Algebra F E]
    [AddCommGroup W] [Module F W] [Fintype W]

theorem power31_degree (B : W ≃ₗ[F] E) {χ : Mask E} (hχ : χ ≠ 0)
    (hn : 263 < Fintype.card W) :
    DegreeAtMost (Fin 5) (fun x => χ ((B x)^31)) ∧
    ¬ DegreeAtMost Four (fun x => χ ((B x)^31)) := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := top_degree (I := Fin 5) χ (B ∘ h)
    refine ⟨c,fun x => ?_⟩
    simpa only [Fintype.card_fin,Function.comp_apply,map_add,map_sum,
      show 2^5-1 = 31 by decide] using hc (B x)
  intro hg
  have hh := (((power31 (A := W) hχ).coordinates B).twist hg)
    (fun _ => id) (fun _ => Function.injective_id)
  simp only [← Exposure.sign_add,double_zero,Exposure.sign_zero,cube,prod_const_one,
    Fintype.expect_const,abs_one] at hh
  have hc : (263:ℝ) < Fintype.card W := by exact_mod_cast hn
  exact (div_lt_one (by linarith : 0 < (Fintype.card W:ℝ))).mpr hc |>.not_ge hh

theorem degree_five {n : ℕ} (B : (Fin n → F) ≃ₗ[F] E) {χ : Mask E}
    (hχ : χ ≠ 0) (hn : 8 < n) :
    DegreeAtMost (Fin 5) (fun x => χ ((B x)^31)) ∧
    ¬ DegreeAtMost Four (fun x => χ ((B x)^31)) := by
  apply power31_degree B hχ
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  exact (by decide : 263 < 2^9).trans_le (Nat.pow_le_pow_right (by decide) hn)

end Arithmetic
