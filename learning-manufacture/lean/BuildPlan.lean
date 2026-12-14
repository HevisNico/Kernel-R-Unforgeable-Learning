module

public import BallRoles
public import TriSumBall

/-! Build the routing plan on every ball passing the deleted-row test. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Oriented
open Masks
open scoped Classical
variable {n m R : ℕ} {H : Host n m} {j k : Fin m} {a : Fin 5} {v : Fin n}

def tree (H : Host n m) (j : Fin m) (R : ℕ) (s : Seed n) : Requests (Fin n) where
  linearRow p f := ∃ k a, Edge H j R k a ∧ a.val < 3 ∧ H k a = p ∧ kids (H k) a = f
  activeRow p f := ∃ k a, Edge H j R k a ∧ 3 ≤ a.val ∧ H k a = p ∧ trio (H k) = f ∧
    s (mate (H k) a) = true

def delay : Source n → ℕ
  | .lin _ _ i => if i.val < 2 then 1 else 0
  | _ => 0

def order (H : Host n m) (j : Fin m) (R : ℕ) (v : Fin n) :=
  2*Distance H j R v + delay (origin H j R v)

theorem later (clean : Clean H j R) (e : Edge H j R k a) (i : Fin 4) :
    order H j R (H k a) < order H j R (kids (H k) a i) := by
  have b : delay (origin H j R (H k a)) ≤ 1 := by
    cases origin H j R (H k a) <;> simp [delay]; split <;> omega
  unfold order
  rw [level clean e]
  omega

def plan (clean : Clean H j R) : Plan n where
  origin := origin H j R
  level := Distance H j R
  order := order H j R
  height := R
  start := H j 0
  tree := tree H j R
  reserved := by
    intro s t h
    have eq (p f) : (tree H j R s).activeRow p f ↔ (tree H j R t).activeRow p f := by
      constructor
      · rintro ⟨k,a,e,b,u,g,hb⟩
        exact ⟨k,a,e,b,u,g,(h _ (idle_mate clean e b)).symm.trans hb⟩
      rintro ⟨k,a,e,b,u,g,hb⟩
      exact ⟨k,a,e,b,u,g,(h _ (idle_mate clean e b)).trans hb⟩
    exact congrArg (Requests.mk (tree H j R s).linearRow) (funext fun p => funext fun f =>
      propext (eq p f))
  roots := by
    intro v h
    rcases source_cases (H := H) (j := j) (R := R) (v := v) with
      z|⟨rfl,_⟩|⟨_,_,_,_,_,_,z⟩|⟨_,_,_,_,_,_,z⟩
    · simp [z] at h
    · exact ⟨rfl,base _ _ _ _⟩
    · simp [z] at h
    · simp [z] at h
  linear := by
    intro v p f i h
    rcases source_cases (H := H) (j := j) (R := R) (v := v) with
      z|⟨_,z⟩|⟨k,a,l,e,b,eq,z⟩|⟨_,_,_,_,_,_,z⟩ <;> rw [z] at h <;> cases h
    subst v
    refine ⟨rfl,level clean e i,later clean e i,?_,fun _ => ⟨k,a,e,b,rfl,rfl⟩⟩
    intro hl
    unfold order
    rw [level clean e,level clean e,level clean e,at_linear clean e b,
      at_linear clean e b,at_linear clean e b]
    simp [delay,hl]
  product := by
    intro v p q f i h
    rcases source_cases (H := H) (j := j) (R := R) (v := v) with
      z|⟨_,z⟩|⟨_,_,_,_,_,_,z⟩|⟨k,a,l,e,b,eq,z⟩ <;> rw [z] at h <;> cases h
    subst v
    refine ⟨rfl,?_,?_,idle_mate clean e b,fun _ hb => ⟨k,a,e,b,rfl,rfl,hb⟩⟩
    · rw [← first (H k) b]; exact level clean e _
    rw [← first (H k) b]; exact later clean e _


private theorem linear_shape (H : Host n m) (k : Fin m) (b : a.val < 3) (z : Seed n) :
    eval H z k = tri (z (H k a)) (z (kids (H k) a 0)) (z (kids (H k) a 1))
      (z (kids (H k) a 2)) (z (kids (H k) a 3)) := by
  have comm : ∀ a b c d e, tri a b c d e = tri b a c d e ∧
      tri a b c d e = tri c a b d e := by decide
  fin_cases a
  · rfl
  · exact (comm _ _ _ _ _).1
  · exact (comm _ _ _ _ _).2
  · contradiction
  · contradiction

private theorem product_shape (H : Host n m) (k : Fin m) (b : 3 ≤ a.val) (z : Seed n) :
    eval H z k = tri (z (trio (H k) 0)) (z (trio (H k) 1)) (z (trio (H k) 2))
      (z (H k a)) (z (mate (H k) a)) := by
  have comm : ∀ a b c d e, tri a b c d e = tri a b c e d := by decide
  fin_cases a
  · contradiction
  · contradiction
  · contradiction
  · rfl
  · exact comm _ _ _ _ _

theorem fits (clean : Clean H j R) (pin : Pin n)
    (far : ∀ v, Near H j ∅ (R+1) v → free pin v) : Fits (plan clean) H pin j := by
  refine ⟨rfl,at_base clean 0,fun i hi => ?_,?_,?_,?_⟩
  · change origin H j R _ = _
    rw [at_base clean i,ite_eq_right hi]
  · intro v h
    change origin H j R v ≠ _ at h
    apply far
    rcases source_cases (H := H) (j := j) (R := R) (v := v) with
      z|⟨rfl,_⟩|⟨k,a,i,e,_,rfl,_⟩|⟨k,a,i,e,b,rfl,_⟩
    · exact (h z).elim
    · exact .root _
    · exact in_range e _
    rw [← first (H k) b]; exact in_range e _
  · intro v p q f i h
    change origin H j R v = _ at h
    rcases source_cases (H := H) (j := j) (R := R) (v := v) with
      z|⟨_,z⟩|⟨_,_,_,_,_,_,z⟩|⟨k,a,l,e,b,eq,z⟩ <;> rw [z] at h <;> cases h
    exact far _ (in_range e 3)
  intro k ne
  by_cases h : ∃ a, Edge H j R k a
  · obtain ⟨a,e⟩ := h
    by_cases b : a.val < 3
    · exact .linear _ _ (linear_shape H k b) (at_linear clean e b)
    exact .product _ _ _ (product_shape H k (le_of_not_gt b))
      (at_product clean e (le_of_not_gt b))
  exact .outside fun _ => .inr (lt_of_not_ge (fun g => h (orient ne g)))

end GrowingDegree.TriSum.Oriented
