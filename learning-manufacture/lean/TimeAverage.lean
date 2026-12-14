module

public import TimeRecords

/-! A finite time, width and correlation bound for general adaptive programs. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open scoped BigOperators Classical

theorem swap_bound {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (g : X → Y → ℂ) {a : ℝ} (h : ∀ y, ‖𝔼 x, g x y‖ ≤ a) :
    ‖𝔼 x, 𝔼 y, g x y‖ ≤ a := by
  rw [Finset.expect_comm]
  exact (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty fun y _ => h y)

namespace Program
variable {I A Q : Type} [DecidableEq I] [Fintype I] {r B : ℕ}
variable (P : Program I A Q) (B m D : ℕ) (out : Q → ℂ)

def retained (r : ℕ) (x : I → A) :=
  (mass (P.path (r := r) B x) D m : ℂ) * out (P.state x (r*B))

theorem expand (r : ℕ) (x : I → A) (f : (I → A) → ℂ) :
    P.retained B m D out r x * f x =
      𝔼 c : Fin r → Bool, 𝔼 i, 𝔼 l, P.weighted B m D i l c out x * f x := by
  rw [retained,mass,cast_avg,Finset.expect_mul,Finset.expect_mul]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases h : keep (P.path B x) m c
  · simp only [weighted,ite_eq_left h,side,Finset.mul_expect,cast_avg,
      Finset.expect_mul]
    exact Finset.expect_comm _ _ _
  simp [weighted,h]

variable [Nonempty I] [Fintype A] [Nonempty A] {f : (I → A) → ℂ} {δ : ℝ}

theorem lost (r : ℕ) (hd : 0 < D) (unit : ∀ q, ‖out q‖ ≤ 1) (uf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(𝔼 x, out (P.state x (r*B)) * f x) - 𝔼 x, P.retained B m D out r x * f x‖ ≤
      penalty (Fintype.card I) r B D m := by
  rw [← Finset.expect_sub_distrib]
  refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  have bound := mass_bounds (P := P.path (r := r) B x) (B := B) (fun _ => P.cap _ _ _ _) hd m
  rw [Fintype.card_fin] at bound
  rw [retained,mul_assoc,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr bound.2)]
  have l := (mul_le_of_le_one_left (norm_nonneg (f x)) (unit (P.state x (r*B)))).trans (uf x)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr bound.2) l).trans (by linarith [bound.1])

variable [Fintype Q]

theorem fixed_time (r : ℕ) (hd : 0 < D) (unit : ∀ q, ‖out q‖ ≤ 1)
    (uf : ∀ x, ‖f x‖ ≤ 1) (hard : productBound f m δ) :
    ‖𝔼 x, out (P.state x (r*B)) * f x‖ ≤ penalty (Fintype.card I) r B D m +
      ((Fintype.card Q:ℝ)*4)^r * (2^(2*D) * δ) := by
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (P.lost B m D out r hd unit uf) ?_)
  simp_rw [expand]
  apply swap_bound
  intro c
  apply swap_bound
  intro i
  exact swap_bound _ fun l => P.records B m D i l c out unit hard

def pad (T : ℕ) : Program I A Q :=
  { P with step := fun t q a => if t < T then P.step t q a else q }

omit [DecidableEq I] [Fintype I] [Nonempty I] [Fintype A] [Nonempty A] [Fintype Q] in
theorem padded (T : ℕ) (x : I → A) (t : ℕ) :
    (P.pad T).state x t = P.state x (min t T) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state,ih]
    by_cases h : t < T
    · rw [min_eq_left h.le,min_eq_left h,state]
      simp [pad,h]
    rw [min_eq_right (by omega : T ≤ t),min_eq_right (by omega : T ≤ t+1)]
    simp [pad,h]

theorem time_bound {T r : ℕ} (ht : T ≤ r*B) (hd : 0 < D) (unit : ∀ q, ‖out q‖ ≤ 1)
    (uf : ∀ x, ‖f x‖ ≤ 1) (hard : productBound f m δ) :
    ‖𝔼 x, out (P.state x T) * f x‖ ≤ penalty (Fintype.card I) r B D m +
      ((Fintype.card Q:ℝ)*4)^r * (2^(2*D) * δ) := by
  simpa only [padded,min_eq_right ht] using (P.pad T).fixed_time B m D out r hd unit uf hard

end Program
end ProbeBounds.Time
