module

public import CoverGirth
public import TripleDistance

/-! Lift short walks in a ternary incidence graph. A chart assigns
integer points modulo a root-dependent modulus, so different components
may use unrelated moduli. -/
@[expose] public section
namespace GrowingDegree.Triple
open Cover Cover.Chart
variable {n m r R : ℕ} {H : Host n m}

abbrev Node (n m : ℕ) := Fin m ⊕ Fin n

structure Painting (H : Host n m) where
  label : Fin m → Fin 3 → Label
  atRow : ∀ k, Function.Injective (label k)
  atVertex : ∀ k l a b, H k a = H l b → label k a = label l b → k = l

namespace Painting
variable {C : Painting H}

structure View (C : Painting H) (j : Fin m) where
  M : ℤ
  point : Node n m → Point
  init : Same M (point (.inl j)) start
  step : ∀ k a, Same M (point (.inr (H k a))) (move (C.label k a) (point (.inl k)))

inductive Link (C : Painting H) (k : Fin m) : Node n m → Label → Node n m → Prop
  | down {l : Fin m} (ne : l ≠ k) (a : Fin 3) :
      Link C k (.inl l) (C.label l a) (.inr (H l a))
  | up {l : Fin m} (ne : l ≠ k) (a : Fin 3) :
      Link C k (.inr (H l a)) (C.label l a) (.inl l)

variable {k j : Fin m} {x y z : Node n m} {i l : Label} {p : Point}

theorem Link.reverse (h : C.Link k x i y) : C.Link k y i x := by
  cases h with
  | down ne a => exact .up ne a
  | up ne a => exact .down ne a

theorem Link.value (h : C.Link k x i y) (t : C.View j) :
    Same t.M (t.point y) (move i (t.point x)) := by
  cases h with
  | @down u _ a => exact t.step u a
  | @up u _ a =>
    have g := (t.step u a).apply (C.label u a)
    rw [twice] at g
    exact g.symm

theorem Link.determined (h : C.Link k x i y) (g : C.Link k x l z)
    (e : i = l) : y = z := by
  cases h with
  | @down u ne a =>
    cases g with
    | down _ b => rw [C.atRow u e]
  | @up u ne a =>
    generalize he : H u a = v at g
    cases g with
    | @up w _ b => exact congrArg Sum.inl (C.atVertex _ _ _ _ he e)

def Ready (i : Label) (p : Point) := p = start ∨ ∃ l, i ≠ l ∧ Cone l p

inductive Lift (C : Painting H) (j k : Fin m) : Node n m → Point → Prop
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

theorem Lift.congruent (h : C.Lift j k x p) (t : C.View j) :
    Same t.M (t.point x) p := by
  induction h with
  | root => exact t.init
  | @next _ _ i _ _ e _ ih => exact (e.value t).trans (ih.apply i)

theorem Lift.last {v : Fin n} (h : C.Lift j k (.inr v) p) {a : Fin 3}
    (eq : v = H k a) : Ready (C.label k a) p := by
  cases h with
  | @next x _ i q _ e ok =>
    right
    refine ⟨i,?_,enter i q ok⟩
    cases e with
    | @down u ne b =>
      intro h
      exact ne (C.atVertex _ _ _ _ eq h.symm)

variable {v : Fin n}

theorem reach (C : Painting H) (ne : k ≠ j) (h : Near H j {k} r v) :
    ∃ p, C.Lift j k (.inr v) p ∧ Small (radius (2*r+1)) p := by
  induction h with
  | @root r i =>
    have g : Small (radius (2*r)) start := by
      have u : (1:ℤ) ≤ radius (2*r) := one_le_pow₀ (by norm_num)
      simp [Cover.Small,start,u,le_trans (by decide : (0:ℤ) ≤ 1) u]
    exact ⟨_,Lift.advance .root (.down ne.symm i),grow _ g⟩
  | @step d l fresh a b _ ih =>
    obtain ⟨p,hp,bound⟩ := ih
    have nl : l ≠ k := by simpa using fresh
    rw [show 2*(d+1)+1 = 2*d+1+1+1 by omega]
    exact ⟨_,(hp.advance (.up nl a)).advance (.down nl b),grow _ (grow _ bound)⟩

theorem endpoint (C : Painting H) (ne : k ≠ j) {a : Fin 3}
    (h : Near H j {k} (R+1) (H k a)) (t : C.View j) :
    ∃ p, Same t.M (t.point (.inl k)) p ∧
      Small (radius (2*(R+1)+1+1)) p ∧ Cone (C.label k a) p := by
  obtain ⟨q,hq,u⟩ := C.reach ne h
  have g := (hq.congruent t).apply (C.label k a)
  have aux := (t.step k a).apply (C.label k a)
  rw [twice] at aux
  exact ⟨_,aux.symm.trans g,grow _ u,enter _ _ (hq.last rfl)⟩

theorem clean (C : Painting H) (t : C.View j)
    (room : 2*radius (2*(R+1)+1+1) < t.M) : Clean H j R := by
  intro k ne a b ha hb
  obtain ⟨p,hp,sp,cp⟩ := C.endpoint ne ha t
  obtain ⟨q,hq,sq,cq⟩ := C.endpoint ne (hb.extend (by rfl) (by omega : R ≤ R+1)) t
  have pq := (hp.symm.trans hq).eq sp sq room
  subst q
  exact C.atRow k (Cover.unique cp cq)

end Painting
end GrowingDegree.Triple
