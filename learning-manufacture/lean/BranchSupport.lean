module

public import BuildPlan
public import MarkedHost

/-! Descendant sets of two different children are disjoint, even
though the host contains arbitrary rows outside the ball. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Oriented
open Marked Events
open scoped Classical
variable {n m R : ℕ} {H : Host n m} {j k : Fin m} {a : Fin 5} {v w u : Fin n}

inductive Below (H : Host n m) (j : Fin m) (R : ℕ) (v : Fin n) : Fin n → Prop
  | self : Below H j R v v
  | child {k : Fin m} {a : Fin 5} (e : Edge H j R k a) (i : Fin 4)
      (prev : Below H j R v (H k a)) : Below H j R v (kids (H k) a i)

theorem Below.trans (h : Below H j R v w) (g : Below H j R w u) : Below H j R v u := by
  induction g with
  | self => exact h
  | child e i _ ih => exact .child e i ih

theorem Below.le (clean : Clean H j R) (h : Below H j R v w) :
    Distance H j R v ≤ Distance H j R w := by
  induction h with
  | self => exact le_rfl
  | child e i _ ih => rw [level clean e]; omega

theorem Below.same (clean : Clean H j R) (h : Below H j R v w)
    (eq : Distance H j R v = Distance H j R w) : v = w := by
  cases h with
  | self => rfl
  | child e i g =>
    rw [level clean e] at eq
    have := g.le clean
    omega

theorem common (clean : Clean H j R) (h : Below H j R v u) (g : Below H j R w u)
    (eq : Distance H j R v = Distance H j R w) : v = w := by
  induction h with
  | self => exact (g.same clean eq.symm).symm
  | @child k a e i h ih =>
    generalize he : kids (H k) a i = y at g
    cases g with
    | self =>
      rw [← he] at eq
      exact (Below.child e i h).same clean eq |>.trans he
    | @child l b f t g =>
      have kl := e.child_unique clean f (diff a i) (diff b t) he
      subst l
      have ab := e.unique clean f
      subst b
      exact ih g

def support (H : Host n m) (j : Fin m) (R : ℕ) (b : Seed m) (v : Fin n) :=
  (Finset.univ.filter fun k => ∃ a, Edge H j R k a ∧ Below H j R v (H k a)).image (paint H b)

theorem mem_support (b : Seed m) (e : Edge H j R k a) :
    paint H b k ∈ support H j R b (H k a) :=
  Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,e,.self⟩,rfl⟩

theorem subset (b : Seed m) (e : Edge H j R k a) (i : Fin 4) :
    support H j R b (kids (H k) a i) ⊆ support H j R b (H k a) := by
  apply Finset.image_mono
  intro l hl
  obtain ⟨hl,d,f,u⟩ := Finset.mem_filter.mp hl
  exact Finset.mem_filter.mpr ⟨hl,d,f,(Below.child e i .self).trans u⟩

theorem absent (clean : Clean H j R) (inj : Function.Injective H) (b : Seed m)
    (e : Edge H j R k a) (i : Fin 4) :
    paint H b k ∉ support H j R b (kids (H k) a i) := by
  intro h
  obtain ⟨l,hl,eq⟩ := Finset.mem_image.mp h
  have kl : l = k := inj (congrArg Prod.fst eq)
  subst l
  obtain ⟨_,d,f,u⟩ := Finset.mem_filter.mp hl
  have ad := e.unique clean f
  subst d
  have g := u.le clean
  rw [level clean e] at g
  omega

theorem siblings (clean : Clean H j R) (inj : Function.Injective H) (b : Seed m)
    (e : Edge H j R k a) {i t : Fin 4} (ne : i ≠ t) :
    Disjoint (support H j R b (kids (H k) a i)) (support H j R b (kids (H k) a t)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hy
  have ql : q = l := inj (congrArg Prod.fst eq)
  subst q
  obtain ⟨_,d,f,u⟩ := Finset.mem_filter.mp hl
  obtain ⟨_,c,g,w⟩ := Finset.mem_filter.mp hq
  have dc := f.unique clean g
  subst c
  have eq' := common clean u w ((level clean e i).trans (level clean e t).symm)
  exact ne (Fin.succAbove_right_injective ((H k).injective eq'))

end GrowingDegree.TriSum.Oriented
