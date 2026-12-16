module

public import ArithIdleSkip

/-! When the node is active, its subtree computes every function
of the remaining coordinates with one read per level. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace PreorderClock
variable {I : Type} [DecidableEq I]

theorem evaluate (x : I → F) (l : List I) (f : (I → F) → F) (w : Option I) (q : State I)
    (hl : l.Nodup) (hf : ∀ y, (∀ i ∈ l, y i = x i) → f y = f x) (hq : ready w q) :
    run x (schedule l f w) q = (some (.inr (f x)),l.length) := by
  induction l generalizing f w q with
  | nil =>
    have h := hf 0 (by simp)
    simp [schedule,run,visit,hq,h]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hc (w : Option I) (q : State I) (hr : ready w q) (b : F) (hb : x i = b) :
        run x (schedule l (fun y => f (Function.update y i b)) w) q =
          (some (.inr (f x)),l.length) := by
      subst b
      refine (ih (fun y => f (Function.update y i (x i))) w q hl ?_ hr).trans ?_
      · intro y hy
        rw [Function.update_eq_self]
        apply hf
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · simp
        have hji : j ≠ i := by rintro rfl; contradiction
        rw [Function.update_of_ne hji,hy j hj]
      rw [Function.update_eq_self]
    rcases cases_bit (x i) with h|h
    · have h₀ := hc none none (Or.inl rfl) 0 h
      simp [schedule,run,visit,hq,h,append,h₀,finished,add_comm]
    have h₀ := wait x l (fun y => f (Function.update y i 0)) none i hi (by simp)
    have h₁ := hc (some i) (some (.inl i)) (Or.inr ⟨i,rfl,rfl⟩) 1 h
    simp [schedule,run,visit,hq,h,append,h₀,h₁,add_comm]

end PreorderClock

end Arithmetic
