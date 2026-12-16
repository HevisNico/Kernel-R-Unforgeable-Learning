module

public import ArithLayerPad

/-! Reachability through adjacent intervals is equivalent to a pair
of paths meeting at a common vertex. No path is chosen globally. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered
variable {I Q : Type} [DecidableEq I] {T : ℕ} (D : Layered I Q T) (x : I → F)

def reaches (t : ℕ) (q : Q) (k : ℕ) (z : Q) := ∃ s, D.path x t q k z s

theorem zero (t : ℕ) (q z : Q) : D.reaches x t q 0 z ↔ z = q := by
  simp [reaches,path]

theorem more (t : ℕ) (q : Q) (k : ℕ) (z : Q) :
    D.reaches x t q (k+1) z ↔
      ∃ u a, D.reaches x t q k u ∧ D.step (t+k) u a z ∧ agrees x a := by
  constructor
  · rintro ⟨s,u,a,r,hp,he,hx,_⟩
    exact ⟨u,a,⟨r,hp⟩,he,hx⟩
  rintro ⟨u,a,⟨r,hp⟩,he,hx⟩
  exact ⟨_,u,a,r,hp,he,hx,rfl⟩

theorem cut (t : ℕ) (q : Q) (k l : ℕ) (z : Q) :
    D.reaches x t q (k+l) z ↔
      ∃ u, D.reaches x t q k u ∧ D.reaches x (t+k) u l z := by
  induction l generalizing z with
  | zero => simp [D.zero]
  | succ l ih =>
    rw [Nat.add_succ,D.more]
    constructor
    · rintro ⟨u,a,hh,he,ha⟩
      obtain ⟨v,hv,hp⟩ := (ih u).mp hh
      refine ⟨v,hv,(D.more _ _ _ _ _).mpr ⟨u,a,hp,?_,ha⟩⟩
      rwa [add_assoc]
    rintro ⟨v,hv,hz⟩
    obtain ⟨u,a,hp,he,ha⟩ := (D.more _ _ _ _ _).mp hz
    exact ⟨u,a,(ih u).mpr ⟨v,hv,hp⟩,by rwa [← add_assoc],ha⟩

end Layered

end Arithmetic
