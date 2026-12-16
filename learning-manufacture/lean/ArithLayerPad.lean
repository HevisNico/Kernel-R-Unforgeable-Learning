module

public import ArithLayered

/-! Padding preserves the set of tested coordinates. The support
budget is assumed only on intervals inside the original horizon. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered
variable {I Q : Type} [Fintype I] [DecidableEq I] {T : ℕ} (D : Layered I Q T)

omit [Fintype I] in
theorem trim (x : I → F) (t : ℕ) (q : Q) (k : ℕ) (z : Q) (s : Finset I) :
    D.path x t q k z s ↔ D.path x t q (min k (T-t)) z s := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : k+1 ≤ T-t
    · rw [min_eq_left h]
    rw [min_eq_right (by omega : T-t ≤ k+1)]
    rw [min_eq_right (by omega : T-t ≤ k)] at ih
    rw [← ih]
    constructor
    · rintro ⟨u,a,r,hp,hs,_,rfl⟩
      rw [step,ite_eq_right (by omega : ¬ t+k < T)] at hs
      obtain ⟨rfl,rfl⟩ := hs
      simpa only [reads,union_empty] using hp
    intro hp
    exact ⟨z,none,s,hp,by simp [step,show ¬ t+k < T by omega],trivial,by simp [reads]⟩

def supports (x : I → F) (t : ℕ) (q : Q) (k : ℕ) (z : Q) :=
  univ.filter (D.path x t q k z)

def bounded (l : ℕ) :=
  ∀ x t q k z, t+k ≤ T → (D.supports x t q k z).card ≤ 2^l

theorem cap {l : ℕ} (h : D.bounded l) (x : I → F) (t : ℕ) (q : Q) (k : ℕ) (z : Q) :
    (D.supports x t q k z).card ≤ 2^l := by
  have he : D.supports x t q k z = D.supports x t q (min k (T-t)) z := by
    ext s
    simp only [supports,mem_filter,mem_univ,true_and]
    exact D.trim x t q k z s
  rw [he]
  by_cases ht : t ≤ T
  · exact h _ _ _ _ _ (by omega)
  rw [show min k (T-t) = 0 by omega]
  have hs : D.supports x t q 0 z ⊆ {∅} := by
    intro s hh
    exact mem_singleton.mpr (mem_filter.mp hh).2.2
  exact (card_le_card hs).trans (by rw [card_singleton]; exact Nat.two_pow_pos _)

end Layered

end Arithmetic
