module

public import SmallSelection

/-! The recorded visits determine the colouring before either verifier is run. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Program
open Binary Quartic
open scoped BigOperators Classical

open ProbeBounds.Time.Small
variable {I A Q : Type} [DecidableEq I] [Fintype I] {r H : ℕ}

def colour (n m : ℕ) (g : Record Q r H) :=
  Small.select n m (fun a => Finset.univ.filter fun j => (g j).2.1 a)

variable (P : Program I A Q) (B m : ℕ) (out : Q → ℂ) (i : Fin H → I)

def passes (r : ℕ) (x : I → A) :=
  keep (P.path (r := r) B x) m
    (Small.select (Fintype.card I) m (sample (P.path B x) i))

def accepted (r : ℕ) (x : I → A) :=
  if P.passes B m i r x then out (P.state x (r*B)) else 0

theorem actual_colour (x : I → A) :
    colour (Fintype.card I) m (P.actual (r := r) B i i x) =
      Small.select (Fintype.card I) m (sample (P.path B x) i) := by
  unfold colour
  apply congrArg
  funext a
  ext j
  simp [sample,visits,actual,tag]

variable [Fintype Q]

theorem accepted_sum (x : I → A) (f : (I → A) → ℂ) :
    P.accepted B m out i r x * f x = ∑ g : Record Q r H, out (P.before g r) *
      ((P.verifier B m i i g (colour (Fintype.card I) m g) true).run x *
       (P.verifier B m i i g (colour (Fintype.card I) m g) false).run x * f x) := by
  simp_rw [verify]
  rw [Finset.sum_eq_single (P.actual B i i x)]
  · rw [before_actual _ _ _ _ _ _ le_rfl,actual_colour,accepted]
    by_cases h : P.passes B m i r x <;> simp only [passes] at h <;> simp [h,passes]
  · intro g _ h
    simp [h]
  simp

variable [Fintype A] {f : (I → A) → ℂ} {δ : ℝ}

theorem accepted_bound (unit : ∀ q, ‖out q‖ ≤ 1) (hard : productBound f m δ) :
    ‖𝔼 x, P.accepted B m out i r x * f x‖ ≤
      ((Fintype.card Q:ℝ)*(2^H*2^H))^r * δ := by
  simp_rw [accepted_sum]
  have swap (g : (I → A) → Record Q r H → ℂ) :
      (𝔼 x, ∑ j, g x j) = ∑ j, 𝔼 x, g x j := by
    simp only [Finset.expect_eq_sum_div_card,div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [swap]
  refine (norm_sum_le _ _).trans ?_
  have card : (Fintype.card (Record Q r H) : ℝ) = ((Fintype.card Q:ℝ)*(2^H*2^H))^r := by
    simp [Record]
  conv => rhs; rw [← card,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Finset.mul_expect,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (unit _)).trans
    (hard _ _ (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _)
      (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _))

end ProbeBounds.Time.Program
