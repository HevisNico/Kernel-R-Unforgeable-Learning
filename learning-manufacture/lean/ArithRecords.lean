module

public import ArithColors

/-! Only the block exits are recorded. Two verifiers certify the unique
execution, with one indicator per colour and no sampled addresses. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {I Q : Type} [Fintype I] [DecidableEq I] {r B m : ℕ} (P : Program I F Q)

def noMarks : Fin 0 → I := Fin.elim0

def check (B m : ℕ) (g : Program.Record Q r 0) (c : Fin r → Bool) (x : I → F) :=
  ind (g = P.actual B noMarks noMarks x ∧ keep (P.path B x) m c)

theorem check_eq (g : Program.Record Q r 0) (c : Fin r → Bool) (x : I → F) :
    check P B m g c x =
      ((P.verifier B m noMarks noMarks g c true).run x).re *
      ((P.verifier B m noMarks noMarks g c false).run x).re := by
  have he := congrArg Complex.re (P.verify B m noMarks noMarks g x c)
  simp only [Program.verifier,Program.run_scan] at he ⊢
  unfold check ind
  split_ifs at * <;> simp_all

variable [Fintype Q] {ε : ℝ} {f : (I → F) → ℝ} (out : Q → ℝ)

def retained (B m : ℕ) (c : Fin r → Bool) (x : I → F) :=
  if keep (P.path B x) m c then out (P.state x (r*B)) else 0

theorem retained_sum (c : Fin r → Bool) (x : I → F) :
    f x * retained P out B m c x =
      ∑ g : Program.Record Q r 0, out (P.before g r) * (f x * check P B m g c x) := by
  rw [sum_eq_single (P.actual B noMarks noMarks x)]
  · rw [Program.before_actual _ _ _ _ _ _ le_rfl]
    by_cases h : keep (P.path B x) m c <;> simp [check,ind,h,retained,mul_comm]
  · intro g _ h
    simp [check,ind,h]
  simp

theorem records (unit : ∀ q, |out q| ≤ 1) (hard : Tests m f ε) (c : Fin r → Bool) :
    |𝔼 x, f x * retained P out B m c x| ≤ (Fintype.card Q:ℝ)^r * ε := by
  simp_rw [retained_sum]
  rw [avg_sum]
  have hc : (Fintype.card (Program.Record Q r 0) : ℝ) = (Fintype.card Q:ℝ)^r := by simp [Program.Record]
  rw [← hc,← card_univ,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro g _
  rw [← mul_expect,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (unit _)).trans ?_
  simp_rw [check_eq]
  exact hard _ _ (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _)
    (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _)

end Arithmetic
