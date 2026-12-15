module

public import M2System

/-! Concrete lessons on equation ports and cyclic links. The singleton is the lost writer. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

namespace Diagram
variable {E V : Type} [Fintype E] (D : Diagram E V) (ρ : Equiv.Perm (Face E))

abbrev Port := Face E ⊕ D.Occ × Bool
abbrev Lesson := Option E ⊕ D.Occ ⊕ D.Occ

def support : D.Lesson → Finset D.Port
  | .inl none => {.inl none}
  | .inl (some e) => {.inl (some (e,true)),.inl (some (e,false))}
  | .inr (.inl o) => {.inr (o,true),.inr (o,false)}
  | .inr (.inr o) => {.inl (ρ.symm o.1),.inr (o,true),.inr ((links D.source).next o,false)}

def inc (p : D.Port) (f : D.Lesson → ℕ) :=
  ∑ j, if p ∈ D.support ρ j then f j else 0

def Repair (f : D.Lesson → ℕ) := f (.inl none) = 0 ∧ ∀ p, D.inc ρ p f = 1

def Safe (o : D.Occ) := ∃ f, D.Repair ρ f ∧ f (.inr (.inr o)) = 0

theorem size (j : D.Lesson) : (D.support ρ j).Nonempty ∧ (D.support ρ j).card ≤ 3 := by
  rcases j with (_|e)|o|o <;> simp [support]

theorem distinct : Function.Injective (D.support ρ) := by
  intro i j h
  have a (p : D.Port) : p ∈ D.support ρ i ↔ p ∈ D.support ρ j := by rw [h]
  rcases i with (_|e)|x|x <;> rcases j with (_|g)|y|y
  all_goals first
    | rfl
    | solve
      | simpa [support] using a (.inl none)
      | simpa [support] using a (.inl (some (e,true)))
      | simpa [support] using a (.inr (x,true))
      | simpa [support] using a (.inr (y,true))
      | simpa [support] using a (.inl (ρ.symm x.1))
      | simpa [support] using a (.inl (ρ.symm y.1))

theorem face_sum (d : Face E) (f : D.Lesson → ℕ) :
    D.inc ρ (.inl d) f = f (.inl (d.map Prod.fst)) +
      ∑ i, f (.inr (.inr ⟨ρ d,i⟩)) := by
  have e : (∑ o : D.Occ, if (Sum.inl d : D.Port) ∈ D.support ρ (.inr (.inr o))
      then f (.inr (.inr o)) else 0) = ∑ i, f (.inr (.inr ⟨ρ d,i⟩)) := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single (ρ d)]
    · simp [support]
    · intro b _ h
      have ne : d ≠ ρ.symm b := fun u => h (by rw [u,Equiv.apply_symm_apply])
      simp [support,ne]
    simp
  rw [inc,Fintype.sum_sum_type,Fintype.sum_sum_type,e]
  rcases d with _|⟨a,b⟩
  · simp [Fintype.sum_option,support]
  cases b <;> simp [Fintype.sum_option,support]

theorem link_true (o : D.Occ) (f : D.Lesson → ℕ) :
    D.inc ρ (.inr (o,true)) f = f (.inr (.inl o)) + f (.inr (.inr o)) := by
  simp [inc,Fintype.sum_sum_type,Fintype.sum_option,support]

theorem link_false (o : D.Occ) (f : D.Lesson → ℕ) :
    D.inc ρ (.inr ((links D.source).next o,false)) f =
      f (.inr (.inl ((links D.source).next o))) + f (.inr (.inr o)) := by
  simp [inc,Fintype.sum_sum_type,Fintype.sum_option,support]

theorem incidence (p : D.Port) :
    (Finset.univ.filter fun j => p ∈ D.support ρ j).card ≤ 3 := by
  have eq : (Finset.univ.filter fun j => p ∈ D.support ρ j).card = D.inc ρ p (fun _ => 1) :=
    by
      rw [Finset.card_filter,inc]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : p ∈ D.support ρ j <;> simp [h]
  rw [eq]
  rcases p with d|⟨o,b⟩
  · rw [face_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have := D.bound (ρ d)
    omega
  cases b
  · obtain ⟨o,rfl⟩ := (links D.source).next.surjective o
    rw [link_false]; decide
  rw [link_true]; decide

end Diagram

end ProbeBounds.Time.Deletion
