module

public import M2Physical

/-! Recording, conflict, unique repair, and decoding of every safe blocked occurrence. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

namespace Diagram
variable {E V : Type} [Fintype E] (D : Diagram E V) (ρ : Equiv.Perm (Face E))

def reference : D.Lesson → ℕ
  | .inr (.inr _) => 0
  | _ => 1

theorem recorded (p : D.Port) : D.inc ρ p D.reference = 1 := by
  rcases p with d|⟨o,b⟩
  · rw [face_sum]
    simp [reference]
  cases b
  · obtain ⟨o,rfl⟩ := (links D.source).next.surjective o
    rw [link_false]; rfl
  rw [link_true]; rfl

theorem blocked (o : D.Occ) :
    ∃ p, p ∈ D.support ρ (.inr (.inl o)) ∧ p ∈ D.support ρ (.inr (.inr o)) := by
  exact ⟨.inr (o,true),by simp [support],by simp [support]⟩

theorem cost :
    Fintype.card E ≤ Fintype.card D.Lesson ∧ Fintype.card D.Lesson ≤ 9*Fintype.card E+5 := by
  have e : Fintype.card D.Occ ≤ 2*(2*Fintype.card E+1) := by
    unfold Occ
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h := Finset.sum_le_sum (s := Finset.univ) fun d _ => D.bound d
    simpa [Face,mul_comm] using h
  simp only [Lesson,Fintype.card_sum,Fintype.card_option]
  omega

end Diagram

variable {p : ℕ} [NeZero p] {V G : Type} [Fintype V] [Fintype G]
  (F : ZMod p → Branch V G) (π : ZMod p → Equiv.Perm G)

theorem conflict :
    ∃ o t : (diagram F).Occ, o ≠ t ∧
      ∃ d, d ∈ (diagram F).support (rotation π) (.inr (.inr o)) ∧
        d ∈ (diagram F).support (rotation π) (.inr (.inr t)) := by
  let d : Face (Eqn p V G) := some ((0,.inl false),true)
  refine ⟨⟨d,⟨0,by change 0 < 2; decide⟩⟩,⟨d,⟨1,by change 1 < 2; decide⟩⟩,?_,
    .inl ((rotation π).symm d),by simp [Diagram.support],by simp [Diagram.support]⟩
  intro h
  have := congrArg (fun o : (diagram F).Occ => o.2.val) h
  exact Nat.zero_ne_one this

def Checks (y : ZMod p) :=
  ∃ v, (shifted F π y).valid v ∧ ∀ i w, (shifted F π i).valid w → i = y ∧ w = v

def decode (o : (diagram F).Occ) : ZMod p := label ((diagram F).source o)

theorem repair {y : ZMod p} (odd : p % 2 = 1) (check : Checks F π y) :
    (∃! f, (diagram F).Repair (rotation π) f) ∧
    ∀ o, (diagram F).Safe (rotation π) o → active y (decode F o) = 0 := by
  obtain ⟨v,h,only⟩ := check
  have ok := (solves_iff F π _).mpr (encode_valid odd h)
  have unique := fun s hs => ((solves_iff F π s).mp hs).unique odd only
  refine ⟨(diagram F).unique _ ok unique,?_⟩
  rintro o ⟨f,r,z⟩
  obtain ⟨s,a,rfl⟩ := (diagram F).recover _ r
  rw [unique s a] at z
  change encode y v ((diagram F).source o) = 0 at z
  by_contra b
  have g : active y (decode F o) = 1 := by unfold active at *; split_ifs at * <;> omega
  exact Nat.zero_ne_one (z.symm.trans (marked odd y v _ g))

end ProbeBounds.Time.Deletion
