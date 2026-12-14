module

public import RowDistance
public import TriSumPlan
public import MarkedRows

/-! Assign each child its unique incoming position and local masking role. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Oriented
open Masks
open scoped Classical
variable {n m R : ℕ} {H : Host n m} {j k : Fin m} {a : Fin 5} {v : Fin n}

def kids (w : Row n) (a : Fin 5) : Fin 4 → Fin n := fun i => w (a.succAbove i)
def trio (w : Row n) : Fin 3 → Fin n := fun i => w ⟨i.val,by omega⟩
def mate (w : Row n) (a : Fin 5) := kids w a 3

theorem first (w : Row n) (ha : 3 ≤ a.val) (i : Fin 3) :
    kids w a ⟨i.val,by omega⟩ = trio w i := by
  unfold kids trio
  apply congrArg w
  revert i ha a
  decide

theorem diff (a : Fin 5) (i : Fin 4) : a.succAbove i ≠ a := Fin.succAbove_ne _ _

structure Place (H : Host n m) (j : Fin m) (R : ℕ) (v : Fin n) where
  row : Fin m
  parent : Fin 5
  pos : Fin 4
  edge : Edge H j R row parent
  eq : kids (H row) parent pos = v

theorem singleton (clean : Clean H j R) (u w : Place H j R v) : u = w := by
  obtain ⟨k,a,i,e,h⟩ := u
  obtain ⟨l,b,t,f,g⟩ := w
  have kl := e.child_unique clean f (diff a i) (diff b t) (h.trans g.symm)
  subst l
  have ab := e.unique clean f
  subst b
  have it := Fin.succAbove_right_injective ((H k).injective (h.trans g.symm))
  subst t
  rfl

theorem level (clean : Clean H j R) (e : Edge H j R k a) (i : Fin 4) :
    Distance H j R (kids (H k) a i) = Distance H j R (H k a) + 1 :=
  e.increase clean (diff a i)

theorem base (H : Host n m) (j : Fin m) (R : ℕ) (i : Fin 5) :
    Distance H j R (H j i) = 0 := Nat.eq_zero_of_le_zero ((Near.root (r := 0) i).dist _)

def role (w : Row n) (a : Fin 5) (i : Fin 4) : Source n :=
  if a.val < 3 then .lin (w a) (kids w a) i
  else if h : i.val < 3 then .prod (w a) (mate w a) (trio w) ⟨i.val,h⟩
  else .idle

def origin (H : Host n m) (j : Fin m) (R : ℕ) (v : Fin n) :=
  if h : Nonempty (Place H j R v) then
    let u := Classical.choice h
    role (H u.row) u.parent u.pos
  else if v = H j 0 then Source.root else .idle

theorem at_child (clean : Clean H j R) (e : Edge H j R k a) (i : Fin 4) :
    origin H j R (kids (H k) a i) = role (H k) a i := by
  let u : Place H j R (kids (H k) a i) := ⟨k,a,i,e,rfl⟩
  have h := Nonempty.intro u
  rw [origin,dite_eq_left h]
  simp only [singleton clean (Classical.choice h) u,u]

theorem at_base (clean : Clean H j R) (i : Fin 5) :
    origin H j R (H j i) = if i = 0 then .root else .idle := by
  have h : ¬ Nonempty (Place H j R (H j i)) := by
    rintro ⟨⟨k,a,t,e,g⟩⟩
    have d := level clean e t
    rw [g,base] at d
    omega
  simp only [origin,dite_eq_right h,(H j).injective.eq_iff]

theorem at_linear (clean : Clean H j R) (e : Edge H j R k a) (ha : a.val < 3)
    (i : Fin 4) : origin H j R (kids (H k) a i) = .lin (H k a) (kids (H k) a) i := by
  rw [at_child clean e,role,ite_eq_left ha]

theorem at_product (clean : Clean H j R) (e : Edge H j R k a) (ha : 3 ≤ a.val)
    (i : Fin 3) : origin H j R (trio (H k) i) =
      .prod (H k a) (mate (H k) a) (trio (H k)) i := by
  rw [← first (H k) ha i,at_child clean e,role,ite_eq_right (not_lt.mpr ha),dite_eq_left i.isLt]

theorem idle_mate (clean : Clean H j R) (e : Edge H j R k a) (ha : 3 ≤ a.val) :
    origin H j R (mate (H k) a) = .idle := by
  rw [mate,at_child clean e,role,ite_eq_right (not_lt.mpr ha),dite_eq_right (by decide)]

theorem in_range (e : Edge H j R k a) (i : Fin 4) :
    Near H j ∅ (R+1) (kids (H k) a i) :=
  .step (by simp) a _ (e.near.extend (Finset.empty_subset _) le_rfl)

theorem source_cases :
    origin H j R v = .idle ∨ (v = H j 0 ∧ origin H j R v = .root) ∨
      (∃ k a i, Edge H j R k a ∧ a.val < 3 ∧ kids (H k) a i = v ∧
        origin H j R v = .lin (H k a) (kids (H k) a) i) ∨
      (∃ k a i, Edge H j R k a ∧ 3 ≤ a.val ∧ trio (H k) i = v ∧
        origin H j R v = .prod (H k a) (mate (H k) a) (trio (H k)) i) := by
  unfold origin
  split
  · next h =>
      let u := Classical.choice h
      by_cases l : u.parent.val < 3
      · exact .inr (.inr (.inl ⟨u.row,u.parent,u.pos,u.edge,l,u.eq,by
          change role (H u.row) u.parent u.pos = _
          rw [role,ite_eq_left l]⟩))
      by_cases t : u.pos.val < 3
      · refine .inr (.inr (.inr ⟨u.row,u.parent,⟨u.pos.val,t⟩,u.edge,le_of_not_gt l,?_,?_⟩))
        · rw [← first (H u.row) (le_of_not_gt l)]; exact u.eq
        change role (H u.row) u.parent u.pos = _
        rw [role,ite_eq_right l,dite_eq_left t]
      left
      change role (H u.row) u.parent u.pos = _
      rw [role,ite_eq_right l,dite_eq_right t]
  split
  · next eq => exact .inr (.inl ⟨eq,rfl⟩)
  exact .inl rfl

end GrowingDegree.TriSum.Oriented
