module

public import ModularFrame
public import RowDistance

/-! Lift an incidence walk to a small integral point. Reversing the
last edge pops it from the walk. No search over cycles is required. -/
@[expose] public section
namespace GrowingDegree.Cover
open TriSum
variable {n m s : ℕ} {H : Host n m}

structure Chart (H : Host n m) (s : ℕ) where
  row : Fin m → Fin 160 × Frame s
  vertex : Fin n → Fin 5 × Frame s
  inj : Function.Injective row
  rule : ∀ k a, vertex (H k a) = (a,shift ((row k).1,a) (row k).2)

namespace Chart
variable (C : Chart H s)

abbrev Node (n m : ℕ) := Fin m ⊕ Fin n

def frame : Node n m → Frame s
  | .inl k => (C.row k).2
  | .inr v => (C.vertex v).2

def label (k : Fin m) (a : Fin 5) : Label := ((C.row k).1,a)

inductive Link (C : Chart H s) (k : Fin m) : Node n m → Label → Node n m → Prop
  | down {l : Fin m} (ne : l ≠ k) (a : Fin 5) :
      Link C k (.inl l) (C.label l a) (.inr (H l a))
  | up {l : Fin m} (ne : l ≠ k) (a : Fin 5) :
      Link C k (.inr (H l a)) (C.label l a) (.inl l)

variable {C} {k j : Fin m} {x y z : Node n m} {i l : Label} {p : Point}

theorem Link.reverse (h : C.Link k x i y) : C.Link k y i x := by
  cases h with
  | down ne a => exact .up ne a
  | up ne a => exact .down ne a

theorem Link.value (h : C.Link k x i y) : C.frame y = shift i (C.frame x) := by
  cases h with
  | down ne a => simp [frame,C.rule,label]
  | up ne a => simp [frame,C.rule,label,shift_twice]

theorem Link.determined (h : C.Link k x i y) (g : C.Link k x l z)
    (e : i = l) : y = z := by
  have eq := h.value.trans ((congrArg (fun a => shift a (C.frame x)) e).trans g.value.symm)
  cases h with
  | @down u ne a =>
    cases g with
    | down _ b =>
      have ab : a = b := congrArg Prod.snd e
      rw [ab]
  | @up u ne a =>
    generalize he : H u a = v at g
    cases g with
    | @up w _ b =>
      exact congrArg Sum.inl (C.inj (Prod.ext (congrArg (fun z : Label => z.1) e) eq))

def Ready (i : Label) (p : Point) := p = start ∨ ∃ l, i ≠ l ∧ Cone l p

inductive Lift (C : Chart H s) (j k : Fin m) : Node n m → Point → Prop
  | root : Lift C j k (.inl j) start
  | next {x y : Node n m} {i : Label} {p : Point} (last : Lift C j k x p)
      (edge : C.Link k x i y) (ok : Ready i p) : Lift C j k y (move i p)

theorem Lift.advance (h : C.Lift j k x p) (e : C.Link k x i y) :
    C.Lift j k y (move i p) := by
  cases h with
  | root => exact .next .root e (.inl rfl)
  | @next u v l q h g ok =>
    by_cases ne : i ≠ l
    · exact .next (.next h g ok) e (.inr ⟨l,ne,enter l q ok⟩)
    have eq := e.determined g.reverse (not_ne_iff.mp ne)
    rw [eq,not_ne_iff.mp ne,twice]
    exact h

theorem Lift.congruent (h : C.Lift j k x p) (t : Point)
    (base : Same (modulus s) (view (C.row j).2 t) start) :
    Same (modulus s) (view (C.frame x) t) p := by
  induction h with
  | root => exact base
  | @next _ _ i _ _ e _ ih =>
    rw [e.value]
    exact (shift_view i _ t).trans (ih.apply i)

theorem Lift.last {v : Fin n} (h : C.Lift j k (.inr v) p) {a : Fin 5}
    (eq : v = H k a) : Ready (C.label k a) p := by
  cases h with
  | @next x _ i q _ e ok =>
    right
    refine ⟨i,?_,enter i q ok⟩
    cases e with
    | @down u ne b =>
      intro h
      have g := congrArg C.vertex eq
      rw [C.rule,C.rule] at g
      have e : shift (C.label u b) (C.row u).2 = shift (C.label k a) (C.row k).2 :=
        congrArg Prod.snd g
      rw [h] at e
      have same := congrArg (shift (C.label u b)) e
      rw [shift_twice,shift_twice] at same
      exact ne (C.inj (Prod.ext (congrArg (fun z : Label => z.1) h.symm) same))

end Chart
end GrowingDegree.Cover
