module

public import TimeRecords
public import SharpSampling

/-! The two verifiers charge each successful execution to its unique record. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open scoped BigOperators Classical
variable {I A Q : Type} [DecidableEq I] [Fintype I] {r B : ℕ}

namespace Program
open Sharp
variable {H : ℕ} [NeZero H]
variable (P : Program I A Q) (B m D : ℕ) (i l : Fin H → I) (c : Fin r → Bool) (out : Q → ℂ)

def selected (D : ℕ) (u : Fin H → Finset (Fin r)) := u (pick D u)

def list_coeff (g : Record Q r H) :=
  (↑(tilt D (selected D (fun a => Finset.univ.filter fun j => (g j).2.1 a)) true c *
    tilt D (selected D (fun a => Finset.univ.filter fun j => (g j).2.2 a)) false c) : ℂ) * out (P.before g r)

def list_weighted (x : I → A) :=
  if keep (P.path B x) m c then
    (↑(tilt D (visits (P.path B x) (anchor (P.path (r := r) B x) D i)) true c * tilt D (visits (P.path B x) (anchor (P.path (r := r) B x) D l)) false c) : ℂ) *
    out (P.state x (r*B)) else 0

omit [Fintype I] [DecidableEq I] in
theorem list_coeff_norm (unit : ∀ q, ‖out q‖ ≤ 1) (g : Record Q r H) :
    ‖P.list_coeff D c out g‖ ≤ (2:ℝ)^(2*D) := by
  rw [list_coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (tilt_pos _ _ _ _) (tilt_pos _ _ _ _)),two_mul,pow_add]
  exact (mul_le_of_le_one_right (mul_nonneg (tilt_pos _ _ _ _) (tilt_pos _ _ _ _))
    (unit _)).trans (mul_le_mul (tilt_bound _ _ _ _) (tilt_bound _ _ _ _)
      (tilt_pos _ _ _ _) (by positivity))

omit [Fintype I] in
theorem list_coeff_actual (x : I → A) :
    P.list_coeff D c out (P.actual B i l x) =
    (↑(tilt D (visits (P.path B x) (anchor (P.path (r := r) B x) D i)) true c * tilt D (visits (P.path B x) (anchor (P.path (r := r) B x) D l)) false c) : ℂ) *
      out (P.state x (r*B)) := by
  rw [list_coeff,before_actual _ _ _ _ _ _ le_rfl]
  have e (a : Fin H) : (Finset.univ.filter fun j : Fin r => (P.actual B i l x j).2.1 a) =
      visits (P.path B x) (i a) := by ext; simp [actual,tag,visits]
  have h (a : Fin H) : (Finset.univ.filter fun j : Fin r => (P.actual B i l x j).2.2 a) =
      visits (P.path B x) (l a) := by ext; simp [actual,tag,visits]
  simp_rw [e,h]
  rfl

variable [Fintype Q]

theorem list_record_sum (x : I → A) (f : (I → A) → ℂ) :
    P.list_weighted B m D i l c out x * f x = ∑ g : Record Q r H, P.list_coeff D c out g *
      ((P.verifier B m i l g c true).run x * (P.verifier B m i l g c false).run x * f x) := by
  simp_rw [verify]
  rw [Finset.sum_eq_single (P.actual B i l x)]
  · rw [list_coeff_actual,list_weighted]
    by_cases h : keep (P.path B x) m c <;> simp [h]
  · intro g _ h
    simp [h]
  simp

variable [Fintype A] {f : (I → A) → ℂ} {δ : ℝ}

theorem list_records (unit : ∀ q, ‖out q‖ ≤ 1) (hard : productBound f m δ) :
    ‖𝔼 x, P.list_weighted B m D i l c out x * f x‖ ≤
      ((Fintype.card Q:ℝ)*(2^H*2^H))^r * (2^(2*D) * δ) := by
  simp_rw [list_record_sum]
  have swap (g : (I → A) → Record Q r H → ℂ) :
      (𝔼 x, ∑ j, g x j) = ∑ j, 𝔼 x, g x j := by
    simp only [Finset.expect_eq_sum_div_card,div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [swap]
  refine (norm_sum_le _ _).trans ?_
  have card : (Fintype.card (Record Q r H) : ℝ) = ((Fintype.card Q:ℝ)*(2^H*2^H))^r := by
    simp [Record]
  rw [← card,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Finset.mul_expect,norm_mul]
  exact mul_le_mul (P.list_coeff_norm D c out unit g)
    (hard _ _ (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _)
      (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _)) (norm_nonneg _) (by positivity)

end Program
end ProbeBounds.Time
