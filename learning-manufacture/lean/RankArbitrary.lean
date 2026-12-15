module

public import QuarticWindow

/-! The kernel test at arbitrary block size, including odd dimensions. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic.AllSizes
open Sampling
open Cubic (support)
open scoped BigOperators Classical

variable {F V Y T Ω : Type} [Field F] [Fintype F] [Fintype Ω] [Nonempty Ω]
  [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup Y] [Module F Y] [Fintype Y]
  [AddCommGroup T] [Module F T] {C : Ω → T} {χ : AddChar F ℂ} {ε : ℝ} {h t : ℕ}

private theorem simplify {p : ℝ} (one : 1 ≤ p) (tiny : ε ≤ (p^(h*t))⁻¹) :
    2 * (p^(h/2))^t * (((p^h)^t)⁻¹ + ε) ≤ 4 / p^(h*t/2) := by
  have hp := zero_lt_one.trans_le one
  rw [← pow_mul,← pow_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right tiny _) (by positivity)).trans ?_
  have e : h/2*t + h*t/2 ≤ h*t := by
    have := Nat.mul_le_mul_right t (show 2*(h/2) ≤ h by omega)
    rw [mul_assoc] at this
    omega
  have w := pow_le_pow_right₀ one e
  rw [pow_add] at w
  field_simp
  nlinarith

theorem rank_tail (hχ : χ ≠ 0) (bias : Fooled χ C ε) (pos : 0 ≤ ε)
    {L : T →ₗ[F] (V →ₗ[F] Y)} (onto : Function.Surjective L)
    (dv : Module.finrank F V = h) (dy : Module.finrank F Y = h)
    (tr : 2*t ≤ h) (tiny : ε ≤ ((Fintype.card F:ℝ)^(h*t))⁻¹) :
    prob (fun s => 2 * Module.finrank F (L (C s)).range < h) ≤
      4 / (Fintype.card F:ℝ)^(h*t/2) := by
  let E := Fin t → F
  have dt : Module.finrank F E = t := by rw [Module.finrank_pi,Fintype.card_fin]
  have one : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have lo (Q : V →ₗ[F] Y) (bad : 2 * Module.finrank F Q.range < h) :
      1 ≤ 2 * ((Fintype.card F:ℝ)^(h/2))^t * prob (pass (E := E) Q) := by
    have eq := Q.finrank_range_add_finrank_ker
    have l := Sampling.lower (E := E) Q (by omega)
    rw [dt] at l
    exact l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one (by omega)) _) (by positivity))
      (by unfold prob; positivity))
  have a := compare (fun s => 2 * Module.finrank F (L (C s)).range < h)
    (fun s => pass (E := E) (L (C s))) (by positivity : 0 ≤
      2 * ((Fintype.card F:ℝ)^(h/2))^t)
    (fun _ => lo _) (upper hχ bias pos onto)
  rw [dt,Module.card_eq_pow_finrank (K := F) (V := Y),dy,Nat.cast_pow] at a
  exact a.trans (simplify one tiny)

end ProbeBounds.Quartic.AllSizes
