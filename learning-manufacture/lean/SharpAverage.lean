module

public import SharpRecords
public import TimeAverage

/-! A finite time, width and correlation bound for general adaptive programs. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open scoped BigOperators Classical

namespace Program
open Sharp
variable (H : ℕ) [NeZero H]
variable {I A Q : Type} [DecidableEq I] [Fintype I] {r B : ℕ}
variable (P : Program I A Q) (B m D : ℕ) (out : Q → ℂ)

def list_retained (r : ℕ) (x : I → A) :=
  (saved (P.path (r := r) B x) D m H : ℂ) * out (P.state x (r*B))

theorem list_expand (r : ℕ) (x : I → A) (f : (I → A) → ℂ) :
    P.list_retained H B m D out r x * f x =
      𝔼 c : Fin r → Bool, 𝔼 i : Fin H → I, 𝔼 l : Fin H → I, P.list_weighted B m D i l c out x * f x := by
  rw [list_retained,saved,cast_avg,Finset.expect_mul,Finset.expect_mul]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases h : keep (P.path B x) m c
  · simp only [list_weighted,ite_eq_left h,side,visits_table,Finset.mul_expect,cast_avg,
      Finset.expect_mul]
    exact Finset.expect_comm _ _ _
  simp [list_weighted,h]

variable [Nonempty I] [Fintype A] [Nonempty A] {f : (I → A) → ℂ} {δ : ℝ}

theorem list_lost (r : ℕ) (hd : 0 < D) (unit : ∀ q, ‖out q‖ ≤ 1) (uf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(𝔼 x, out (P.state x (r*B)) * f x) - 𝔼 x, P.list_retained H B m D out r x * f x‖ ≤
      Sharp.penalty (Fintype.card I) r B D m H := by
  rw [← Finset.expect_sub_distrib]
  refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  have bound := saved_bounds (H := H) (P := P.path (r := r) B x) (B := B) (fun _ => P.cap _ _ _ _) hd m
  rw [Fintype.card_fin] at bound
  rw [list_retained,mul_assoc,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr bound.2)]
  have l := (mul_le_of_le_one_left (norm_nonneg (f x)) (unit (P.state x (r*B)))).trans (uf x)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr bound.2) l).trans (by linarith [bound.1])

variable [Fintype Q]

theorem list_fixed_time (r : ℕ) (hd : 0 < D) (unit : ∀ q, ‖out q‖ ≤ 1)
    (uf : ∀ x, ‖f x‖ ≤ 1) (hard : productBound f m δ) :
    ‖𝔼 x, out (P.state x (r*B)) * f x‖ ≤ Sharp.penalty (Fintype.card I) r B D m H +
      ((Fintype.card Q:ℝ)*(2^H*2^H))^r * (2^(2*D) * δ) := by
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (P.list_lost H B m D out r hd unit uf) ?_)
  simp_rw [list_expand]
  apply swap_bound
  intro c
  apply swap_bound
  intro i
  exact swap_bound _ fun l => P.list_records B m D i l c out unit hard

theorem list_time_bound {T r : ℕ} (ht : T ≤ r*B) (hd : 0 < D) (unit : ∀ q, ‖out q‖ ≤ 1)
    (uf : ∀ x, ‖f x‖ ≤ 1) (hard : productBound f m δ) :
    ‖𝔼 x, out (P.state x T) * f x‖ ≤ Sharp.penalty (Fintype.card I) r B D m H +
      ((Fintype.card Q:ℝ)*(2^H*2^H))^r * (2^(2*D) * δ) := by
  simpa only [padded,min_eq_right ht] using (P.pad T).list_fixed_time H B m D out r hd unit uf hard

end Program
end ProbeBounds.Time
