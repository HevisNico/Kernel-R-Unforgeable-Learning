module

public import ExposureWeighted
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

/-! A moment bound with the choice of direction and labelled tree inside
the expectation. Each direction may have its own index type. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {X J : Type} [Fintype X] [Nonempty X] {t : ℕ}

theorem even_avg (g : X → ℝ) (t : ℕ) :
    (𝔼 x, g x)^(2*t) ≤ 𝔼 x, (g x)^(2*t) := by
  have hw : ∑ _ : X, (Fintype.card X:ℝ)⁻¹ = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have he := (even_two_mul t).convexOn_pow (𝕜 := ℝ) |>.map_sum_le
    (p := g) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,← mul_sum] at he
  rwa [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,div_eq_inv_mul,div_eq_inv_mul]

omit [Nonempty X] in
theorem avg_sum (s : Finset J) (g : J → X → ℝ) :
    (𝔼 x, ∑ j ∈ s, g j x) = ∑ j ∈ s, 𝔼 x, g j x := by
  simp only [expect_eq_sum_div_card,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem selected_moment {B : J → Type} (s : Finset J) (b : ∀ j, Finset (B j))
    (W : ∀ j, B j → X → ℝ) (g : X → ℝ) (choice : ∀ x, ∃ j ∈ s, ∃ a ∈ b j, g x = W j a x)
    {A : ℕ} (size : ∀ j ∈ s, (b j).card ≤ A) {H : ℝ} (pos : 0 ≤ H)
    (bound : ∀ j ∈ s, ∀ a ∈ b j, (𝔼 x, (W j a x)^(2*t)) ≤ H) :
    (𝔼 x, g x)^(2*t) ≤ s.card * ((A:ℝ)*H) := by
  let f := fun j x => ∑ a ∈ b j, (W j a x)^(2*t)
  have he (x) : (g x)^(2*t) ≤ ∑ j ∈ s, f j x := by
    obtain ⟨j,hj,a,ha,hg⟩ := choice x
    rw [hg]
    refine le_trans ?_ (single_le_sum (f := fun i => f i x)
      (fun i _ => sum_nonneg fun _ _ => (even_two_mul _).pow_nonneg _) hj)
    exact single_le_sum (f := fun u => (W j u x)^(2*t))
      (fun _ _ => (even_two_mul _).pow_nonneg _) ha
  have hb (j) (hj : j ∈ s) : (𝔼 x, f j x) ≤ A*H := by
    unfold f
    rw [avg_sum _ (fun a x => (W j a x)^(2*t))]
    refine (sum_le_sum (bound _ hj)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size j hj) pos
  refine (even_avg _ _).trans ((expect_le_expect (fun x _ => he x)).trans ?_)
  rw [avg_sum _ f]
  exact (sum_le_sum hb).trans (by rw [sum_const,nsmul_eq_mul])

end Exposure
