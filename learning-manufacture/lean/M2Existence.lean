module

public import M2Evaluate
public import M2Tensor

/-! Nonuniform linear-size circuits for good ternary quartics at every power of four. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

def Realized (n h : ℕ) (C : Tensor (Fin n) Trit) :=
  ∃ (W A : Type) (_ : Fintype W) (_ : Fintype A) (P : Circuit n W A),
    P.Computes (form C) ∧ Fintype.card W + Fintype.card A ≤ h*n

theorem linear_ternary : ∃ h : ℕ, ∀ t : ℕ,
    ∃ C : Tensor (Fin (4^t)) Trit, Good C ∧ Realized (4^t) h C := by
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/24 by norm_num)
    (show rate < 1 by unfold rate; norm_num)
  obtain ⟨k,hk⟩ := bias_length
  refine ⟨103+10*d+8*k,?_⟩
  intro t
  obtain ⟨E,codeE,fast⟩ := encoder hd.le t
  obtain ⟨p,hp⟩ := fix_series codeE hk
  obtain ⟨G,sz,j,hj⟩ := compute_series fast p
  refine ⟨series E p,hp,G.W,G.R,G.fw,G.fr,{ G.C with output := j },?_,?_⟩
  · intro x
    exact ⟨G.val x,G.ok x,hj x,G.unique x⟩
  exact sz.trans (by nlinarith [show 0 < (4:ℕ)^t by positivity])

end ProbeBounds.Time.Deletion
