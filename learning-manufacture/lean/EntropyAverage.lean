module

public import EntropyRecords

/-! Charge discarded inputs before averaging the two independent lists. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Program
open Binary Quartic
open scoped BigOperators Classical

open Sharp
variable {I A Q : Type} [DecidableEq I] [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]
variable {r S : ℕ} (H : ℕ) [NeZero H] (P : Program I A Q) (B m D : ℕ)
variable (out : Q → ℂ) (U : Fin r → Finset Q) (cost : (I → A) → ℝ)
variable {f : (I → A) → ℂ} {δ : ℝ}

theorem mask_lost (hd : 0 < D) (unit : ∀ q, ‖out q‖ ≤ 1) (uf : ∀ x, ‖f x‖ ≤ 1)
    (pos : ∀ x, 0 ≤ cost x) (bad : ∀ x, ¬ P.allowed B U x → 1 ≤ cost x) :
    ‖(𝔼 x, out (P.state x (r*B)) * f x) -
      𝔼 x, P.mask B U x * (P.list_retained H B m D out r x * f x)‖ ≤
      Sharp.penalty (Fintype.card I) r B D m H + 𝔼 x, cost x := by
  rw [← Finset.expect_sub_distrib]
  refine (norm_avg _).trans ?_
  conv => rhs; lhs; rw [← Fintype.expect_const (ι := I → A) (Sharp.penalty (Fintype.card I) r B D m H)]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ => ?_
  have bound := saved_bounds (H := H) (P := P.path (r := r) B x) (B := B) (fun _ => P.cap _ _ _ _) hd m
  rw [Fintype.card_fin] at bound
  have l := (mul_le_of_le_one_left (norm_nonneg (f x)) (unit (P.state x (r*B)))).trans (uf x)
  rw [mask]
  split
  · rw [one_mul,list_retained,mul_assoc,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr bound.2),norm_mul]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr bound.2) l).trans (by linarith [bound.1,pos x])
  next h =>
    rw [zero_mul,sub_zero,norm_mul]
    exact l.trans (by linarith [bound.1,bound.2,bad x h])

theorem mask_bound (hd : 0 < D) (unit : ∀ q, ‖out q‖ ≤ 1) (uf : ∀ x, ‖f x‖ ≤ 1)
    (pos : ∀ x, 0 ≤ cost x) (bad : ∀ x, ¬ P.allowed B U x → 1 ≤ cost x)
    (hw : ∀ j, (U j).card ≤ 2^S) (pd : 0 ≤ δ) (hard : productBound f m δ) :
    ‖𝔼 x, out (P.state x (r*B)) * f x‖ ≤
      Sharp.penalty (Fintype.card I) r B D m H + (𝔼 x, cost x) +
      ((2:ℝ)^S*(2^H*2^H))^r * (2^(2*D) * δ) := by
  refine (norm_le_norm_sub_add _ _).trans
    (add_le_add (P.mask_lost H B m D out U cost hd unit uf pos bad) ?_)
  simp_rw [list_expand, Finset.mul_expect]
  apply swap_bound
  intro c
  apply swap_bound
  intro i
  exact swap_bound _ fun l => P.restricted B m D i l c out U pd hw unit hard

end ProbeBounds.Time.Program
