module

public import ArithPowerDraw

/-! The averaged cube criterion is invariant under arbitrary binary basis
changes and polynomial twists. For the thirty-first power the cost is exactly 263 over the sample count. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {E V W A : Type} [Field E] [Algebra F E] [Fintype E] [AddCommGroup V] [Fintype V]
  [AddCommGroup W] [Fintype W] [Fintype A] [Nonempty A] {η : ℝ}

def Average (A : Type) [Fintype A] (f : V → ℝ) (η : ℝ) :=
  ∀ u : Four → A → V, (∀ i, Function.Injective (u i)) →
    (𝔼 z, 𝔼 w, |cube f (dirs u z w)|) ≤ η

omit [Nonempty A] in
theorem Average.twist {f : V → ℝ} (hf : Average A f η)
    {p : V → F} (hp : DegreeAtMost Four p) : Average A (fun x => f x * sign (p x)) η := by
  intro u hu
  have he (h : Four → V) : |cube (fun x => f x * sign (p x)) h| = |cube f h| := by
    obtain ⟨c,hc⟩ := hp h
    unfold cube
    simp_rw [prod_mul_distrib,← Exposure.sign_sum,hc,← expect_mul,abs_mul,abs_sign,mul_one]
  simp_rw [he]
  exact hf u hu

omit [Nonempty A] in
theorem Average.coordinates [Module F W] [Module F V] {f : V → ℝ} (hf : Average A f η)
    (B : W ≃ₗ[F] V) : Average A (fun x => f (B x)) η := by
  intro u hu
  let v := fun i a => B (u i a)
  have he (z w) : cube (fun x => f (B x)) (dirs u z w) = cube f (dirs v z w) :=
    Fintype.expect_equiv B.toEquiv _ _ (fun x => by simp [v,dirs,map_sum])
  simp_rw [he]
  exact hf v (fun i => B.injective.comp (hu i))

theorem power31 {χ : Mask E} (hχ : χ ≠ 0) :
    Average A (fun x => sign (χ (x^31))) (263/(Fintype.card A:ℝ)) := by
  intro u hu
  refine expect_le univ_nonempty ?_
  intro z _
  have hh := power_average hχ u hu (false,false) z
  rw [show Fintype.card Four = 4 by decide] at hh
  norm_num [power] at hh
  refine hh.trans_eq ?_
  ring

end Arithmetic
