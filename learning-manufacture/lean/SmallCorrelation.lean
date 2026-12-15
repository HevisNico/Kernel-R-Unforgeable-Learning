module

public import SmallRecords

/-! A finite correlation bound with exponential sampling error for arbitrary adaptive programs. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Program
open Binary Quartic
open scoped BigOperators Classical

variable {I A Q : Type} [DecidableEq I] [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]
  {r T D L : ℕ} [NeZero L] {f : (I → A) → ℂ} {δ : ℝ}
variable (P : Program I A Q) (H B m : ℕ) (out : Q → ℂ)

theorem rejected_bound (hd : 0 < D)
    (small : Sharp.penalty (Fintype.card I) r B D (4*m) L < 1)
    (unit : ∀ q, ‖out q‖ ≤ 1) (uf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(𝔼 x, out (P.state x (r*B)) * f x) -
      𝔼 x, 𝔼 i : Fin H → I, P.accepted B m out i r x * f x‖ ≤
      Small.failure (Fintype.card I) r m H := by
  rw [← Finset.expect_sub_distrib]
  refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  have ok := Small.witness (P := P.path (r := r) B x) (m := m) (L := L)
    (fun _ => P.cap _ _ _ _) hd (by rw [Fintype.card_fin]; exact small)
  have tail := Small.selection (H := H) ok
  rw [Sampling.indicator,Fintype.card_fin] at tail
  conv => lhs; arg 1; lhs; rw [← Fintype.expect_const (ι := Fin H → I)
    (out (P.state x (r*B)) * f x)]
  rw [← Finset.expect_sub_distrib]
  refine (norm_avg _).trans (le_trans ?_ tail)
  refine Finset.expect_le_expect fun i _ => ?_
  by_cases a : P.passes B m i r x
  · simp [accepted,a,show keep (P.path (r := r) B x) m
      (Small.select (Fintype.card I) m (Small.sample (P.path B x) i)) from a]
  rw [accepted,ite_eq_right a,zero_mul,sub_zero,norm_mul]
  unfold passes at a
  rw [ite_eq_left a]
  exact (mul_le_of_le_one_left (norm_nonneg _) (unit _)).trans (uf _)

variable [Fintype Q]

theorem sample_fixed_time (hd : 0 < D)
    (small : Sharp.penalty (Fintype.card I) r B D (4*m) L < 1)
    (unit : ∀ q, ‖out q‖ ≤ 1) (uf : ∀ x, ‖f x‖ ≤ 1) (hard : productBound f m δ) :
    ‖𝔼 x, out (P.state x (r*B)) * f x‖ ≤ Small.failure (Fintype.card I) r m H +
      ((Fintype.card Q:ℝ)*(2^H*2^H))^r * δ := by
  refine (norm_le_norm_sub_add _ _).trans
    (add_le_add (P.rejected_bound H B m out hd small unit uf) ?_)
  exact swap_bound _ fun i => P.accepted_bound B m out i unit hard

theorem sample_time_bound (ht : T ≤ r*B) (hd : 0 < D)
    (small : Sharp.penalty (Fintype.card I) r B D (4*m) L < 1)
    (unit : ∀ q, ‖out q‖ ≤ 1) (uf : ∀ x, ‖f x‖ ≤ 1) (hard : productBound f m δ) :
    ‖𝔼 x, out (P.state x T) * f x‖ ≤ Small.failure (Fintype.card I) r m H +
      ((Fintype.card Q:ℝ)*(2^H*2^H))^r * δ := by
  simpa only [padded,min_eq_right ht] using
    (P.pad T).sample_fixed_time H B m out hd small unit uf hard

end ProbeBounds.Time.Program
