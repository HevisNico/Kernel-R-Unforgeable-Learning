module

public import ArithLayerCut

/-! Paths of a multiple of the block length correspond to complete
lists of boundary vertices. The initial vertex is fixed separately. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered
variable {I Q : Type} [DecidableEq I] {T : ℕ} (D : Layered I Q T)

theorem chain (x : I → F) (B r t : ℕ) (q z : Q) :
    D.reaches x t q (r*B) z ↔ ∃ g : Fin r → Q, Fin.cons (α := fun _ => Q) q g (Fin.last r) = z ∧
      ∀ j : Fin r, D.reaches x (t+j.val*B) (Fin.cons (α := fun _ => Q) q g j.castSucc) B (g j) := by
  induction r generalizing t q with
  | zero =>
    rw [zero_mul,D.zero]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0,rfl,fun i => Fin.elim0 i⟩
    rintro ⟨g,hg,_⟩
    exact hg.symm
  | succ r ih =>
    rw [Nat.succ_mul,add_comm (r*B),D.cut]
    constructor
    · rintro ⟨u,hq,hu⟩
      obtain ⟨g,hg,h⟩ := (ih (t+B) u).mp hu
      refine ⟨Fin.cons (α := fun _ => Q) u g,?_,?_⟩
      · change Fin.cons (α := fun _ => Q) q (Fin.cons (α := fun _ => Q) u g) (Fin.last r).succ = z
        rw [Fin.cons_succ]
        exact hg
      intro j
      cases j using Fin.cases with
      | zero => simpa using hq
      | succ j => simpa [Fin.castSucc_succ,Nat.succ_mul,add_assoc,add_comm,add_left_comm] using h j
    rintro ⟨g,hg,h⟩
    refine ⟨g 0,by simpa using h 0,(ih _ _).mpr ⟨Fin.tail (α := fun _ => Q) g,?_,?_⟩⟩
    · rw [Fin.cons_self_tail]
      change Fin.cons (α := fun _ => Q) q g (Fin.last r).succ = z at hg
      rwa [Fin.cons_succ] at hg
    intro j
    rw [Fin.cons_self_tail]
    simpa [Fin.castSucc_succ,Fin.tail_def,Nat.succ_mul,add_assoc,add_comm,add_left_comm] using h j.succ

end Layered

end Arithmetic
