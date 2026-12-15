module

public import ProbeMoments

/-! The same random list is used on both sides of the square.
The resulting kernel depends on the intersection of the two sets. -/
@[expose] public section
noncomputable section
namespace ProbeBounds
open scoped BigOperators ComplexConjugate Classical

variable {I Z : Type} [DecidableEq I] [Fintype Z] {U : Finset I} {d : ℕ}

def marked (H : Z → Finset I) (h : Z → ℂ) (J : Fin d → ↥U) (z : Z) :=
  if hits (H z) J then h z else 0

def kernel (U : Finset I) (d : ℕ) (H : Z → Finset I) (h : Z → ℂ) (z w : Z) :=
  (↑(density (H z ∩ H w) U ^ d) : ℂ) * (h z * conj (h w))

omit [Fintype Z] in
theorem mark_pair (H : Z → Finset I) (h : Z → ℂ) (sub : ∀ z, H z ⊆ U) (z w : Z) :
    (𝔼 J : Fin d → ↥U, marked H h J z * conj (marked H h J w)) =
      kernel U d H h z w := by
  have e (J : Fin d → ↥U) : hits (H z ∩ H w) J ↔ hits (H z) J ∧ hits (H w) J := by
    simp [hits,forall_and]
  rw [kernel,← marks ((Finset.inter_subset_left : H z ∩ H w ⊆ H z).trans (sub z)),
    ← gate]
  refine Finset.expect_congr rfl fun J _ => ?_
  by_cases a : hits (H z) J <;> by_cases b : hits (H w) J <;>
    simp [marked,e,a,b]

def energy (U : Finset I) (d : ℕ) (H : Z → Finset I) (h : Z → ℂ) :=
  𝔼 J : Fin d → ↥U, ‖𝔼 z, marked H h J z‖^2

theorem expand_energy (H : Z → Finset I) (h : Z → ℂ) (sub : ∀ z, H z ⊆ U) :
    (energy U d H h : ℂ) = 𝔼 z, 𝔼 w, kernel U d H h z w := by
  rw [energy,cast_avg]
  simp_rw [square]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun w _ => mark_pair H h sub z w

omit [DecidableEq I] in
theorem energy_lower (H : Z → Finset I) (h : Z → ℂ) (sub : ∀ z, H z ⊆ U)
    (hu : U.Nonempty) {r : ℝ} (same : ∀ z, h z ≠ 0 → density (H z) U ^ d = r) :
    r^2 * ‖𝔼 z, h z‖^2 ≤ energy U d H h := by
  have mean (z) : (𝔼 J : Fin d → ↥U, marked H h J z) = (r : ℂ) * h z := by
    unfold marked
    rw [gate,marks (sub z)]
    by_cases hz : h z = 0
    · simp [hz]
    rw [same z hz]
  have : Nonempty ↥U := hu.to_subtype
  have t := jensen (fun J : Fin d → ↥U => 𝔼 z, marked H h J z)
  rw [Finset.expect_comm] at t
  simp_rw [mean] at t
  rw [← Finset.mul_expect,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at t
  exact t

end ProbeBounds
