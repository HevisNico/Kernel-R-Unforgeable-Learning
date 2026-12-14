module

public import RouteWitness
public import TriSumRouting

/-! Pair the reserved variable coins with fresh independent row marks
by an involution. No conditioning on feasibility is needed. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Oriented
open Marked Events
open scoped Classical BigOperators

variable {n m R : ℕ} {H : Host n m} {j : Fin m}

def reserved (H : Host n m) (j : Fin m) (R : ℕ) (k : Fin m) (v : Fin n) :=
  ∃ a, Edge H j R k a ∧ 3 ≤ a.val ∧ mate (H k) a = v

def align (H : Host n m) (j : Fin m) (R : ℕ) (z : Seed n × Seed m) : Seed n × Seed m :=
  (fun v => if h : ∃ k, reserved H j R k v then z.2 h.choose else z.1 v,
   fun k => if h : ∃ v, reserved H j R k v then z.1 h.choose else z.2 k)

theorem aligned (clean : Clean H j R) (z : Seed n × Seed m) {k v}
    (h : reserved H j R k v) :
    (align H j R z).1 v = z.2 k ∧ (align H j R z).2 k = z.1 v := by
  have x : ∃ k, reserved H j R k v := ⟨k,h⟩
  have y : ∃ v, reserved H j R k v := ⟨v,h⟩
  obtain ⟨a,e,_,eq⟩ := h
  obtain ⟨b,f,_,eq'⟩ := x.choose_spec
  obtain ⟨c,g,_,eq''⟩ := y.choose_spec
  have h1 := f.child_unique clean e (diff b 3) (diff a 3) (eq'.trans eq.symm)
  have h2 := g.unique clean e
  have h3 : y.choose = v := eq''.symm.trans (h2 ▸ eq)
  simp only [align,dite_eq_left x,dite_eq_left y,h1,h3,and_self]

theorem invol (clean : Clean H j R) : Function.Involutive (align H j R) := by
  intro z
  apply Prod.ext
  · funext v
    by_cases h : ∃ k, reserved H j R k v
    · obtain ⟨k,hk⟩ := h
      rw [(aligned clean _ hk).1,(aligned clean _ hk).2]
    simp [align,h]
  funext k
  by_cases h : ∃ v, reserved H j R k v
  · obtain ⟨v,hv⟩ := h
    rw [(aligned clean _ hv).2,(aligned clean _ hv).1]
  simp [align,h]

theorem fail_bound (clean : Clean H j R) (inj : Function.Injective H) (d : ℕ) :
    (𝔼 s, bit (fails (plan clean) d s)) ≤ cost H R (needed d) := by
  let f := fun z : Seed n × Seed m =>
    flag (Function.Injective H ∧ ∃ v, witness R (needed d) v (sample (paint H z.2)))
  have eq := Fintype.expect_equiv (invol clean).toPerm
    (fun z => f (align H j R z)) f (fun _ => rfl)
  have left : (𝔼 z : Seed n × Seed m, bit (fails (plan clean) d z.1)) =
      𝔼 s, bit (fails (plan clean) d s) := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    simp
  have right : (𝔼 z, f z) = cost H R (needed d) := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    simp [f,cost]
  rw [← left,← right,← eq]
  refine Finset.expect_le_expect fun z _ => ?_
  by_cases h : fails (plan clean) d z.1 = true
  · have u : ¬ Masks.feasible (tree H j R z.1) R (needed d) (H j 0) := by
      unfold fails at h
      exact of_decide_eq_true h
    have a : Aligned H j R z.1 (align H j R z).2 :=
      fun k i e b => (aligned clean z (k := k) (v := mate (H k) i) ⟨i,e,b,rfl⟩).2
    have v := global_witness clean inj a (needed d) u
    have g : ∃ v, witness R (needed d) v (sample (paint H (align H j R z).2)) := ⟨_,v⟩
    simp [bit,h,f,flag,inj,g]
  rw [bit,ite_eq_right h]
  exact flag_nonneg _

end GrowingDegree.TriSum.Oriented
