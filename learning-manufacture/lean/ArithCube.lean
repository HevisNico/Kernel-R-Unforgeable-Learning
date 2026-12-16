module

public import ArithDependence
public import ArithDecay

/-! Cube cancellation with a polynomial phase given by the finite-difference
criterion. At top degree the difference can be any constant. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {I A V E : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
  [AddCommGroup V] [Fintype V] {δ : ℝ}

def Cancels (I : Type) [Fintype I] [DecidableEq I] (f : V → ℝ) (δ : ℝ) : Prop :=
  (∀ x, |f x| ≤ 1) ∧ ∀ h : I → V, Free h → |cube f h| ≤ δ

def DegreeAtMost (I : Type) [Fintype I] [DecidableEq I] (p : V → F) : Prop :=
  ∀ h : I → V, ∃ c, ∀ x, ∑ t ∈ (univ : Finset I).powerset, p (x+∑ i ∈ t, h i) = c

theorem Cancels.twist {f : V → ℝ} (hf : Cancels I f δ)
    {p : V → F} (hp : DegreeAtMost I p) : Cancels I (fun x => f x * sign (p x)) δ := by
  refine ⟨fun x => by simpa only [abs_mul,abs_sign,mul_one] using hf.1 x,?_⟩
  intro h hh
  obtain ⟨c,hc⟩ := hp h
  unfold cube
  simp_rw [prod_mul_distrib,← sign_sum,hc,← expect_mul,abs_mul,abs_sign,mul_one]
  exact hf.2 h hh

omit [DecidableEq I] in
theorem cube_bound {f : V → ℝ} (hu : ∀ x, |f x| ≤ 1) (h : I → V) :
    |cube f h| ≤ 1 := by
  refine (avg_abs_le (fun x => ∏ t ∈ (univ : Finset I).powerset, f (x + ∑ i ∈ t, h i))).trans
    (le_trans ?_ (Fintype.expect_const (ι := V) _).le)
  apply expect_le_expect
  intro x _
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hu _)

theorem Cancels.average {f : V → ℝ} (hf : Cancels I f δ) (hd : 0 ≤ δ)
    (u : I → A → V) (hu : ∀ i, Function.Injective (u i)) :
    (𝔼 z, 𝔼 w, cube f (dirs u z w)) ≤
      δ + ((2^Fintype.card I-1:ℕ):ℝ)/Fintype.card A := by
  refine le_trans ?_ (Fintype.expect_const (ι := I → A) _).le
  apply expect_le_expect
  intro z _
  exact (le_abs_self _).trans ((abs_avg (fun w => ¬ Free (dirs u z w)) hd
    (fun _ => cube_bound hf.1 _) (fun w h => hf.2 _ (not_not.mp h))).trans
      (add_le_add_right (dependence u hu z) _))

variable [Field E] [Fintype E] [Algebra F E]

theorem inverse_cancels (I : Type) [Fintype I] [DecidableEq I]
    (hw : SimplePoleBound E) {χ : Mask E} (hχ : χ ≠ 0) :
    Cancels I (fun x => sign (χ x⁻¹)) (beta (Fintype.card E) (2^Fintype.card I)) := by
  refine ⟨fun _ => (abs_sign _).le,?_⟩
  intro h hh
  have he := parity hw (univ : Finset I).powerset (fun t => ∑ i ∈ t, h i)
    (fun _ => χ) (by simp) (distinct hh).injOn (fun _ _ => hχ)
  simpa only [cube,sign_sum,card_powerset,card_univ] using he

end Arithmetic
