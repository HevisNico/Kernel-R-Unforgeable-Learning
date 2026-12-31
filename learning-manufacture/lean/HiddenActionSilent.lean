import HiddenActionSlot
import HiddenActionResidual

/-! # The subthreshold branch carries its own residual to the next slot. -/

noncomputable section

namespace HiddenAction

open Recovery

def Arrives (o : Spike) : Prop := On o (fun t => 0 ≤ t ∧ t ≤ 2)

def Close (i : Input) : Prop :=
  On i.1 (fun s => On i.2 (fun t => |s-t| ≤ 0.011))

def afterSilence (c : Cell) (i : Input) : Cell :=
  ⟨write c.d (mask i), profile c i 32, c.b⟩

private theorem amp_le {k n : ℕ} (h : k ≤ n+1) : amp k ≤ gain n := by
  unfold amp
  split
  · exact (gain_pos n).le
  · exact gain_mono (by omega)

theorem small_amp {p : Dose} (hp : Small p) :
    amp p.1 + amp p.2 ≤ gain 2 + gain 1 := by
  rcases hp with h|h
  · exact add_le_add (amp_le h.1) (amp_le h.2)
  · rw [add_comm]
    exact add_le_add (amp_le h.2) (amp_le h.1)

theorem small_flag {p : Dose} (hp : Small p) : flag p = false := by
  simp only [flag, decide_eq_false_iff_not]
  unfold Small at hp
  omega

theorem single_flag {p : Dose} (hp : Single p) : flag p = true := by
  rcases hp with rfl|rfl <;> rfl

theorem mixed_flag {p : Dose} (hp : Mixed p) : flag p = true := by
  rcases hp with rfl|rfl <;> rfl

theorem joint_flag {p : Dose} (hp : Joint p) : flag p = true := by
  rcases hp with rfl|rfl <;> rfl

private theorem new_dose {n : ℕ} {u : Bool} (h : n ≤ 3) (hu : code n u ≤ 3) :
    n + u.toNat ≤ 3 := by
  cases u
  · exact h
  · exact hu

private theorem z_write (n : ℕ) (u : Spike) :
    z (n + u.isSome.toNat) = z n + delta zDelta u none := by
  cases u with
  | none => exact (add_zero _).symm
  | some a =>
    change z (n + 1) = z n + zDelta a none
    rw [zDelta_none]
    unfold z
    push_cast
    ring

private theorem b_quiet (o : Spike) : delta bDelta o none = 0 := by
  cases o <;> simp [delta]

theorem Arrives.bound {o : Spike} (ho : Arrives o) : ageOrigin o ≤ 2 := by
  cases o with
  | none => norm_num [ageOrigin]
  | some t => exact (ho t rfl).2

theorem slot_silent {c : Cell} {i : Input} (hc : Valid c)
    (h₁ : Arrives i.1) (h₂ : Arrives i.2) (ht : Close i)
    (hp : Small (pair c.d (mask i))) :
    Slot c i none (afterSilence c i) := by
  have H := residual hc.lo hc.hi (amp_nn _) (amp_nn _) h₁.bound h₂.bound (small_amp hp)
  have he : Events c i none (profile c i 32) :=
    .silent H.1 (fun s hs t ht' => silent_order (ht s hs t ht'))
  refine ⟨hc, h₁, h₂, he, z_write _ _, z_write _ _, ?_, ?_⟩
  · rw [b_quiet, b_quiet, add_zero, add_zero]; rfl
  · have hh : (pair c.d (mask i)).1 ≤ 3 ∧ (pair c.d (mask i)).2 ≤ 3 := by
      unfold Small at hp
      omega
    exact ⟨new_dose hc.left hh.1, new_dose hc.right hh.2, H.2.1, H.2.2, hc.recovery⟩

end HiddenAction
