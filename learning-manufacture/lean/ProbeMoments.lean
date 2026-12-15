module

public import ProbeTree

/-! Second moments of finite complex averages and probabilities
of keeping an ordered list of independent marks. -/
@[expose] public section
noncomputable section
namespace ProbeBounds
open scoped BigOperators ComplexConjugate Classical

variable {X Y : Type} [Fintype X]

theorem norm_avg (f : X → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ :=
  RCLike.norm_expect_le (K := ℂ)

theorem cauchy (f g : X → ℂ) :
    ‖𝔼 x, f x * g x‖^2 ≤ (𝔼 x, ‖f x‖^2) * 𝔼 x, ‖g x‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_avg fun x => f x * g x) 2
  simp only [norm_mul] at h
  exact h.trans (Finset.expect_mul_sq_le_sq_mul_sq _ _ _)

theorem jensen [Nonempty X] (f : X → ℂ) :
    ‖𝔼 x, f x‖^2 ≤ 𝔼 x, ‖f x‖^2 := by
  simpa using cauchy (fun _ => 1) f

theorem square (f : X → ℂ) :
    (↑(‖𝔼 x, f x‖^2) : ℂ) = 𝔼 x, 𝔼 y, f x * conj (f y) := by
  have e : conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
    simp [Finset.expect_eq_sum_div_card]
  rw [Complex.sq_norm,← Complex.mul_conj,e,Fintype.expect_mul_expect]

theorem cast_avg (f : X → ℝ) :
    (↑(𝔼 x, f x) : ℂ) = 𝔼 x, (f x : ℂ) := by
  simp [Finset.expect_eq_sum_div_card]

def prob (P : X → Prop) : ℝ := (Fintype.card {x // P x} : ℝ) / Fintype.card X

theorem gate (P : X → Prop) (a : ℂ) :
    (𝔼 x, if P x then a else 0) = (prob P : ℂ) * a := by
  rw [Finset.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,prob,Fintype.card_subtype]
  push_cast
  ring

theorem real_gate (P : X → Prop) (a : ℝ) :
    (𝔼 x, if P x then a else 0) = prob P * a := by
  rw [Finset.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,prob,Fintype.card_subtype]
  ring

variable {I : Type} {S U : Finset I} {d : ℕ}

def hits (S : Finset I) (J : Fin d → ↥U) := ∀ i, (J i).val ∈ S
def density (S U : Finset I) : ℝ := (S.card : ℝ) / U.card

theorem marks (sub : S ⊆ U) :
    prob (hits (d := d) (U := U) S) = density S U ^ d := by
  let e : {J : Fin d → ↥U // hits S J} ≃ (Fin d → ↥S) := {
    toFun := fun J i => ⟨(J.val i).val,J.property i⟩
    invFun := fun w => ⟨fun i => ⟨(w i).val,sub (w i).property⟩,fun i => (w i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [prob,Fintype.card_congr e]
  simp [density,div_pow]

end ProbeBounds
