module

public import M2Switch

/-! A cycle through the occurrences of each signal enforces equality with two link ports per occurrence. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {X V E : Type}

theorem one_cycle (X : Type) [Fintype X] :
    ∃ π : Equiv.Perm X, ∀ f : X → ℕ, (∀ x, f (π x) = f x) → ∀ x y, f x = f y := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨Equiv.refl _,fun _ _ x => isEmptyElim x⟩
  | inr h =>
    let _ : NeZero (Fintype.card X) := ⟨Fintype.card_pos.ne'⟩
    let e : X ≃ ZMod (Fintype.card X) := Fintype.equivOfCardEq (ZMod.card _).symm
    refine ⟨e.trans ((Equiv.addRight 1).trans e.symm),?_⟩
    intro f a x y
    have step (i : ℕ) : f (e.symm (e x+i)) = f x := by
      induction i with
      | zero => simp
      | succ i ih =>
        have u := a (e.symm (e x+i))
        simpa [add_assoc,ih] using u.trans ih
    simpa using (step (e y-e x).val).symm

structure Links (v : X → V) where
  next : Equiv.Perm X
  same : ∀ x, v (next x) = v x
  factor : ∀ f : X → ℕ, (∀ x, f (next x) = f x) → ∃ s : V → ℕ, ∀ x, f x = s (v x)

def links [Fintype X] (v : X → V) : Links v := by
  choose π h using fun i => one_cycle {x // v x = i}
  let e := Equiv.sigmaFiberEquiv v
  let t := Equiv.sigmaCongrRight π
  refine ⟨e.symm.trans (t.trans e),fun x => (π (v x) ⟨x,rfl⟩).property,?_⟩
  intro f a
  refine ⟨fun i => if u : ∃ x, v x = i then f u.choose else 0,?_⟩
  intro x
  have ex : ∃ y, v y = v x := ⟨x,rfl⟩
  dsimp only
  rw [dite_eq_left ex]
  refine h (v x) (fun y => f y.val) ?_ ⟨x,rfl⟩ ⟨ex.choose,ex.choose_spec⟩
  rintro ⟨y,hy⟩
  have b (i : V) (z : {x // v x = i}) : f (π i z).val = f z.val := by
    obtain ⟨z,rfl⟩ := z
    exact a z
  exact b _ _

abbrev Face (E : Type) := Option (E × Bool)

structure Diagram (E V : Type) where
  arity : Face E → ℕ
  bound : ∀ d, arity d ≤ 2
  src : (d : Face E) → Fin (arity d) → V

namespace Diagram
variable (D : Diagram E V)

abbrev Occ := (d : Face E) × Fin (D.arity d)

def source (o : D.Occ) := D.src o.1 o.2

def total (s : V → ℕ) (d : Face E) := ∑ i, s (D.src d i)

def Solves (ρ : Equiv.Perm (Face E)) (s : V → ℕ) :=
  D.total s (ρ none) = 1 ∧ ∀ e, pair (D.total s (ρ (some (e,true)))) (D.total s (ρ (some (e,false))))

end Diagram

end ProbeBounds.Time.Deletion
