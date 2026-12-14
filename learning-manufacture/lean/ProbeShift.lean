module

public import ProbeMoments
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Character cancellation by translation in one direction, and a
second-moment bound by translation in a separate direction. -/
@[expose] public section
noncomputable section
namespace ProbeBounds
open scoped BigOperators ComplexConjugate Classical

variable {V F : Type} [AddCommGroup V] [Fintype V] [Field F] [Fintype F]
  (χ : AddChar F ℂ) (g : V → F)

theorem translate (f : V → ℂ) (u : V) :
    (𝔼 x, f (x+u)) = 𝔼 x, f x := Fintype.expect_equiv (Equiv.addRight u) _ _ fun _ => rfl

omit [Fintype F] in
theorem cancel (hχ : χ ≠ 0) [Module F V] (L : V →ₗ[F] F) (ne : L ≠ 0)
    (shift : V → V) (eq : ∀ x w, g (x + shift w) - g x = L w) :
    (𝔼 x, χ (g x)) = 0 := by
  obtain ⟨b,hb⟩ := AddChar.ne_zero_iff.mp hχ
  have ex : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact ne (LinearMap.ext h)
  obtain ⟨v,hv⟩ := ex
  let w := (b / L v) • v
  have e : L w = b := by simp [w,hv]
  have h (x) : χ (g (x+shift w)) = χ b * χ (g x) := by
    rw [sub_eq_iff_eq_add.mp (eq x w),e,χ.map_add_eq_mul]
  have t := translate (fun x => χ (g x)) (shift w)
  simp_rw [h] at t
  rw [← Finset.mul_expect] at t
  by_contra hn
  exact hb ((mul_eq_right₀ hn).mp t)

variable [Module F V] (U : V →ₗ[F] V)

def delta (u x : V) := g (x+U u) - g x

theorem pair_shift (x v : V) :
    (𝔼 u, χ (g (x+U u)) * conj (χ (g (x+U v)))) =
      𝔼 u, χ (delta g U u (x+U v)) := by
  rw [← translate (fun u => χ (g (x+U u)) * conj (χ (g (x+U v)))) v]
  refine Finset.expect_congr rfl fun u _ => ?_
  rw [delta,sub_eq_add_neg,χ.map_add_eq_mul,χ.map_neg_eq_conj,map_add,add_comm (U u),add_assoc]

theorem shift_square (x : V) :
    (↑(‖𝔼 u, χ (g (x+U u))‖^2) : ℂ) = 𝔼 v, 𝔼 u, χ (delta g U u (x+U v)) := by
  rw [square,Finset.expect_comm]
  exact Finset.expect_congr rfl fun v _ => pair_shift χ g U x v

theorem shift_mean :
    (↑(𝔼 x, ‖𝔼 u, χ (g (x+U u))‖^2) : ℂ) = 𝔼 u, 𝔼 x, χ (delta g U u x) := by
  rw [cast_avg]
  simp_rw [shift_square]
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl ?_).trans (Fintype.expect_const _)
  intro v _
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun u _ => translate (fun x => χ (delta g U u x)) (U v)

theorem shift_bound :
    ‖𝔼 x, χ (g x)‖^2 ≤ 𝔼 u, ‖𝔼 x, χ (delta g U u x)‖ := by
  have e : (𝔼 x, 𝔼 u, χ (g (x+U u))) = 𝔼 x, χ (g x) := by
    rw [Finset.expect_comm]
    exact (Finset.expect_congr rfl fun u _ =>
      translate (fun x => χ (g x)) (U u)).trans (Fintype.expect_const _)
  rw [← e]
  refine (jensen _).trans ?_
  have h : 0 ≤ 𝔼 x, ‖𝔼 u, χ (g (x+U u))‖^2 :=
    Finset.expect_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg h,← Real.norm_eq_abs,← Complex.norm_real,shift_mean]
  exact norm_avg _

end ProbeBounds
