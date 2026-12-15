module

public import M2Bias

/-! Evaluate the ordered quartic using three multiplication gates per product and one accumulator. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {q : ℕ} [Fact q.Prime]

variable {n m d : ℕ}

def productAt (y : Word q (2*n)) (i : Addr n) := y i.1 * y i.2.1 * y i.2.2.1 * y i.2.2.2

theorem form_term (E : Encoder q n) (p : Pick q n) (x : Word q n) :
    form (term E p) x = p.2 * productAt (E x) p.1 := by
  have rev (y : Word q (2*n)) (i : Addr n) :
      productAt y i = y i.2.2.2 * y i.2.2.1 * y i.2.1 * y i.1 := by unfold productAt; ring
  simp only [form,term,Pi.smul_apply,smul_eq_mul,sample,outer,times,Cubic.monomial,
    Fintype.sum_prod_type,rev,entry_sum]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem form_series (E : Encoder q n) (p : Fin m → Pick q n) (x : Word q n) :
    form (series E p) x = ∑ i, (p i).2 * productAt (E x) (p i).1 := by
  simp only [form,series,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => form_term E (p i) x

theorem compute_series [NeZero n] {E : Encoder q n} (fast : Efficient d E)
    (p : Fin m → Pick q n) : ∃ G : Graph q n, G.cost ≤ n+2+(100+10*d)*n+8*m ∧
      G.Has (form (series E p)) := by
  obtain ⟨G,sz,z,h⟩ := start (q := q) n
  obtain ⟨H,u,v⟩ := fast G id z h
  let f := fun i x => productAt (E x) (p i).1
  have build (i) (J : Graph q n) (a) (w : Within H J a) :
      ∃ U, Within J U 6 ∧ U.Has (f i) := by
    let j := (p i).1
    obtain ⟨A,b,hb⟩ := append_gate (w.1 (v j.1)) (w.1 (v j.2.1)) (· * ·)
    obtain ⟨B,c,hc⟩ := append_gate hb (b.1 (w.1 (v j.2.2.1))) (· * ·)
    obtain ⟨U,r,hr⟩ := append_gate hc (c.1 (b.1 (w.1 (v j.2.2.2)))) (· * ·)
    exact ⟨U,(b.trans c).trans r,hr⟩
  obtain ⟨J,w,q⟩ := collect Finset.univ f 6 build
  obtain ⟨U,r,s⟩ := weighted (fun i => (p i).2) f (w.1 (u.1 z))
    (fun i => q i (Finset.mem_univ _))
  have b := ((u.trans w).trans r).2
  simp only [Finset.card_univ,Fintype.card_fin] at b
  refine ⟨U,by omega,?_⟩
  obtain ⟨j,hj⟩ := s
  exact ⟨j,fun x => (hj x).trans (form_series E p x).symm⟩

end ProbeBounds.Time.Deletion
