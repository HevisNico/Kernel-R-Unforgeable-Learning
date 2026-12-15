module

public import TimeVerify

/-! The two verifiers charge each successful execution to its unique record. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open scoped BigOperators Classical
variable {I A Q : Type} [DecidableEq I] [Fintype I] {r B : ℕ}

def productBound [Fintype A] (f : (I → A) → ℂ) (m : ℕ) (δ : ℝ) :=
  ∀ R B : Tree I A, R.bounded → R.misses m → B.bounded → B.misses m →
    ‖𝔼 x, R.run x * B.run x * f x‖ ≤ δ

namespace Program
variable (P : Program I A Q) (B m D : ℕ) (i l : I) (c : Fin r → Bool) (out : Q → ℂ)

def coeff (g : Record Q r 1) :=
  (↑(tilt D (Finset.univ.filter fun j => (g j).2.1 0) true c *
    tilt D (Finset.univ.filter fun j => (g j).2.2 0) false c) : ℂ) * out (P.before g r)

def weighted (x : I → A) :=
  if keep (P.path B x) m c then
    (↑(tilt D (visits (P.path B x) i) true c * tilt D (visits (P.path B x) l) false c) : ℂ) *
    out (P.state x (r*B)) else 0

omit [Fintype I] [DecidableEq I] in
theorem coeff_norm (unit : ∀ q, ‖out q‖ ≤ 1) (g : Record Q r 1) :
    ‖P.coeff D c out g‖ ≤ (2:ℝ)^(2*D) := by
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (tilt_pos _ _ _ _) (tilt_pos _ _ _ _)),two_mul,pow_add]
  exact (mul_le_of_le_one_right (mul_nonneg (tilt_pos _ _ _ _) (tilt_pos _ _ _ _))
    (unit _)).trans (mul_le_mul (tilt_bound _ _ _ _) (tilt_bound _ _ _ _)
      (tilt_pos _ _ _ _) (by positivity))

omit [Fintype I] in
theorem coeff_actual (x : I → A) :
    P.coeff D c out (P.actual B (fun _ : Fin 1 => i) (fun _ => l) x) =
    (↑(tilt D (visits (P.path B x) i) true c * tilt D (visits (P.path B x) l) false c) : ℂ) *
      out (P.state x (r*B)) := by
  rw [coeff,before_actual _ _ _ _ _ _ le_rfl]
  have e : (Finset.univ.filter fun j : Fin r => (P.actual B (fun _ : Fin 1 => i) (fun _ => l) x j).2.1 0) =
      visits (P.path B x) i := by ext; simp [actual,tag,visits]
  have h : (Finset.univ.filter fun j : Fin r => (P.actual B (fun _ : Fin 1 => i) (fun _ => l) x j).2.2 0) =
      visits (P.path B x) l := by ext; simp [actual,tag,visits]
  rw [e,h]

variable [Fintype Q]

theorem record_sum (x : I → A) (f : (I → A) → ℂ) :
    P.weighted B m D i l c out x * f x = ∑ g : Record Q r 1, P.coeff D c out g *
      ((P.verifier B m (fun _ => i) (fun _ => l) g c true).run x * (P.verifier B m (fun _ => i) (fun _ => l) g c false).run x * f x) := by
  simp_rw [verify]
  rw [Finset.sum_eq_single (P.actual B (fun _ : Fin 1 => i) (fun _ => l) x)]
  · rw [coeff_actual,weighted]
    by_cases h : keep (P.path B x) m c <;> simp [h]
  · intro g _ h
    simp [h]
  simp

variable [Fintype A] {f : (I → A) → ℂ} {δ : ℝ}

theorem records (unit : ∀ q, ‖out q‖ ≤ 1) (hard : productBound f m δ) :
    ‖𝔼 x, P.weighted B m D i l c out x * f x‖ ≤
      ((Fintype.card Q:ℝ)*4)^r * (2^(2*D) * δ) := by
  simp_rw [record_sum]
  have swap (g : (I → A) → Record Q r 1 → ℂ) :
      (𝔼 x, ∑ j, g x j) = ∑ j, 𝔼 x, g x j := by
    simp only [Finset.expect_eq_sum_div_card,div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [swap]
  refine (norm_sum_le _ _).trans ?_
  have card : (Fintype.card (Record Q r 1) : ℝ) = ((Fintype.card Q:ℝ)*4)^r := by
    simp [Record]
  rw [← card,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Finset.mul_expect,norm_mul]
  exact mul_le_mul (P.coeff_norm D c out unit g)
    (hard _ _ (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _)
      (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _)) (norm_nonneg _) (by positivity)

end Program
end ProbeBounds.Time
