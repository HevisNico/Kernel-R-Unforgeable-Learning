module

public import M2Build
public import M2Amplify

/-! Gate counts for grouped weighted sums and collections of independent outputs. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {q : ℕ} [Fact q.Prime]

variable {N : ℕ} {G : Graph q N} {I J : Type}

omit [Fact q.Prime] in
theorem collect (s : Finset I) (f : I → Word q N → ZMod q) (k : ℕ)
    (build : ∀ i (H : Graph q N) a, Within G H a →
      ∃ U, Within H U k ∧ U.Has (f i)) :
    ∃ H, Within G H (k*s.card) ∧ ∀ i ∈ s, H.Has (f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨G,by simpa using Within.refl G,by simp⟩
  | insert i s hi ih =>
    obtain ⟨H,e,h⟩ := ih
    obtain ⟨U,u,t⟩ := build i H _ e
    refine ⟨U,by rw [Finset.card_insert_of_notMem hi,Nat.mul_succ]; exact e.trans u,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|a
    · exact t
    exact u.1 (h j a)

theorem grouped [DecidableEq J] (s : Finset I) (dst : I → J) (c : I → ZMod q)
    (f : I → Word q N → ZMod q) (zero : G.Has (fun _ => 0)) (ready : ∀ i, G.Has (f i)) :
    ∃ H, Within G H (2*s.card) ∧ ∀ j, H.Has
      (fun x => ∑ i ∈ s, if dst i = j then c i*f i x else 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨G,by simpa using Within.refl G,by simpa using fun _ : J => zero⟩
  | insert i s hi ih =>
    obtain ⟨H,e,h⟩ := ih
    obtain ⟨U,u,t⟩ := append_gate (e.1 (ready i)) (h (dst i)) (fun v w => c i*v+w)
    refine ⟨U,by rw [Finset.card_insert_of_notMem hi,Nat.mul_succ]; exact e.trans u,?_⟩
    intro j
    by_cases a : dst i = j
    · subst j
      simpa only [Finset.sum_insert hi,ite_true] using t
    simpa only [Finset.sum_insert hi,ite_eq_right a,zero_add] using u.1 (h j)

theorem weighted [Fintype I] (c : I → ZMod q) (f : I → Word q N → ZMod q)
    (zero : G.Has (fun _ => 0)) (ready : ∀ i, G.Has (f i)) :
    ∃ H, Within G H (2*Fintype.card I) ∧ H.Has (fun x => ∑ i, c i*f i x) := by
  obtain ⟨H,e,h⟩ := grouped Finset.univ (fun _ => ()) c f zero ready
  exact ⟨H,by simpa using e,by simpa using h ()⟩

variable {n d : ℕ}

theorem build_compress (b : Scatter n) (x : Word q N → Word q (4*n))
    (zero : G.Has (fun _ => 0)) (ready : ∀ i, G.Has (fun z => x z i)) :
    ∃ H, Within G H (64*n) ∧ ∀ j, H.Has (fun z => compress b (x z) j) := by
  obtain ⟨H,e,h⟩ := grouped Finset.univ b (fun _ => 1) (fun i z => x z i.1) zero
    (fun i => ready i.1)
  simp only [Finset.card_univ,Edges,Fintype.card_prod,Fintype.card_fin] at e
  exact ⟨H,e.mono (by omega),fun j => by simpa [compress] using h j⟩

theorem build_amplify (g : Rows q n d) (x : Word q N → Word q (2*n))
    (zero : G.Has (fun _ => 0)) (ready : ∀ i, G.Has (fun z => x z i)) :
    ∃ H, Within G H (2*d*(4*n)) ∧ ∀ j, H.Has (fun z => amplify g (x z) j) := by
  have b (j : Fin (4*n)) (H : Graph q N) (a : ℕ) (u : Within G H a) :
      ∃ U, Within H U (2*d) ∧ U.Has (fun z => amplify g (x z) j) := by
    simpa [amplify,row] using weighted (fun i => (g j i).2)
      (fun i z => x z (g j i).1) (u.1 zero) (fun i => u.1 (ready _))
  obtain ⟨H,e,h⟩ := collect Finset.univ (fun j z => amplify g (x z) j) _ b
  exact ⟨H,by simpa using e,fun j => h j (Finset.mem_univ _)⟩

end ProbeBounds.Time.Deletion
