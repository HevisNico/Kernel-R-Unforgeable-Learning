module

public import M2Ports

/-! Exact cover equations recover the signal values. Each displaced writer is forced. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

namespace Diagram
variable {E V : Type} [Fintype E] (D : Diagram E V) (ρ : Equiv.Perm (Face E))

def cover (s : V → ℕ) : D.Lesson → ℕ
  | .inl none => 0
  | .inl (some e) => 1 - D.total s (ρ (some (e,true)))
  | .inr (.inl o) => 1 - s (D.source o)
  | .inr (.inr o) => s (D.source o)

omit [Fintype E] in
theorem value_le {s : V → ℕ} (h : D.Solves ρ s) (o : D.Occ) : s (D.source o) ≤ 1 := by
  have a : ∀ d, D.total s (ρ d) ≤ 1 := by
    rintro (_|⟨e,b⟩)
    · exact h.1.le
    cases b
    · rw [← (h.2 e).1]; exact (h.2 e).2
    exact (h.2 e).2
  have z := a (ρ.symm o.1)
  rw [Equiv.apply_symm_apply] at z
  exact le_trans (Finset.single_le_sum (f := fun i => s (D.src o.1 i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ o.2)) z

theorem realizes {s : V → ℕ} (h : D.Solves ρ s) : D.Repair ρ (D.cover ρ s) := by
  refine ⟨rfl,?_⟩
  rintro (d|⟨o,b⟩)
  · rw [face_sum]
    change D.cover ρ s (.inl (d.map Prod.fst)) + D.total s (ρ d) = 1
    rcases d with _|⟨e,b⟩
    · simp [cover,h.1]
    have := (h.2 e).2
    cases b <;> simp only [Option.map,cover,← (h.2 e).1] <;> omega
  cases b
  · obtain ⟨o,rfl⟩ := (links D.source).next.surjective o
    rw [link_false]
    simp only [cover,(links D.source).same]
    have := D.value_le ρ h o
    omega
  rw [link_true]
  simp only [cover]
  have := D.value_le ρ h o
  omega

theorem recover {f : D.Lesson → ℕ} (h : D.Repair ρ f) :
    ∃ s, D.Solves ρ s ∧ f = D.cover ρ s := by
  have tie (o : D.Occ) :
      f (.inr (.inr ((links D.source).next o))) = f (.inr (.inr o)) := by
    have a := (D.link_true ρ ((links D.source).next o) f).symm.trans (h.2 _)
    have b := (D.link_false ρ o f).symm.trans (h.2 _)
    omega
  obtain ⟨s,e⟩ := (links D.source).factor (fun o => f (.inr (.inr o))) tie
  have side (d : Face E) : f (.inl (d.map Prod.fst)) + D.total s (ρ d) = 1 := by
    have a := (D.face_sum ρ d f).symm.trans (h.2 _)
    simp_rw [e] at a
    exact a
  refine ⟨s,⟨?_,?_⟩,?_⟩
  · simpa [h.1] using side none
  · intro j
    have a := side (some (j,true))
    have b := side (some (j,false))
    simp only [Option.map] at a b
    unfold pair
    omega
  funext j
  rcases j with (_|j)|o|o
  · exact h.1
  · have a := side (some (j,true))
    simp only [Option.map] at a
    rw [cover]; omega
  · have a := (D.link_true ρ o f).symm.trans (h.2 _)
    rw [e] at a
    rw [cover]; omega
  exact e o

theorem unique {s : V → ℕ} (ok : D.Solves ρ s) (only : ∀ w, D.Solves ρ w → w = s) :
    ∃! f, D.Repair ρ f := by
  refine ⟨D.cover ρ s,D.realizes ρ ok,?_⟩
  intro f h
  obtain ⟨w,hw,rfl⟩ := D.recover ρ h
  rw [only w hw]

end Diagram

end ProbeBounds.Time.Deletion
