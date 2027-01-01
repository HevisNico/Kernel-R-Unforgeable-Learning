import HiddenActionSync

/-!
# Refinement of a dose-table row

The output inputs use the actual firing times in this slot, delayed by
one. The only closely spaced pair needed for training comes from two
single strong pulses. No equality of their residual charges is used.
-/

noncomputable section

namespace HiddenAction

structure Row (c : Cell) (i : Input) (o : Spike) (c' : Cell) : Prop where
  slot : Slot c i o c'
  fires : o.isSome = flag (pair c.d (mask i))
  doses : c'.d = advance c.d (mask i)

structure UpRow (c : Cell) (m : Mask) (o : Spike) (c' : Cell) : Prop
    extends Row c (drive m) o c' where
  time : On o (fun t => 0 ≤ t ∧ t ≤ 1)
  exactTime : Single (pair c.d m) → On o (fun t => 0.65317 < t ∧ t < 0.65319)

variable {c c' : Cell} {m : Mask} {i : Input} {o : Spike}

theorem silent_row (hc : Valid c) (h₁ : Arrives i.1) (h₂ : Arrives i.2)
    (ht : Close i) (hp : Small (pair c.d (mask i))) : Row c i none (afterSilence c i) := by
  refine ⟨slot_silent hc h₁ h₂ ht hp, (small_flag hp).symm, ?_⟩
  rw [advance, small_flag hp]; rfl

theorem firing_row {t : ℝ} (h : Slot c i (some t) (rest c.d))
    (hf : flag (pair c.d (mask i)) = true) : Row c i (some t) (rest c.d) := by
  refine ⟨h,hf.symm,?_⟩
  rw [advance,hf]; rfl

theorem up_row (hc : Valid c) (hp : UpOK (pair c.d m)) :
    ∃ o c', UpRow c m o c' := by
  rcases hp with h|h|h
  · obtain ⟨h₁,h₂,ht⟩ := drive_time m
    exact ⟨_,_,silent_row hc h₁ h₂ ht (by rw [mask_drive]; exact h),
      on_none _,fun _ => on_none _⟩
  · obtain ⟨hs,hl,hr⟩ := slot_drive hc (single_sum h) (by norm_num) (by norm_num)
      (by norm_num) single_bounds
    refine ⟨_,_,firing_row hs (by rw [mask_drive]; exact single_flag h),?_,?_⟩
    · rw [on_some]; constructor <;> linarith
    · exact fun _ => (on_some _ _).mpr ⟨hl,hr⟩
  · obtain ⟨hs,hl,hr⟩ := slot_drive hc (mixed_sum h) (by norm_num) (by norm_num)
      (by norm_num) mixed_bounds
    refine ⟨_,_,firing_row hs (by rw [mask_drive]; exact mixed_flag h),?_,?_⟩
    · rw [on_some]; constructor <;> linarith
    · intro e
      have hh := (mixed_sum h).symm.trans (single_sum e)
      linarith [gain_pos 0]

def send (o : Spike) : Spike := o.map (fun t => 1+t)

def links (u v : Spike) : Input := (send u, send v)

theorem UpRow.arrival (h : UpRow c m o c') : Arrives (send o) := by
  have ht := h.time
  cases o with
  | none => exact on_none _
  | some t =>
    rw [on_some] at ht
    change On (some (1 + t)) _
    rw [on_some]
    constructor <;> linarith

theorem UpRow.delayed {s : ℝ} (h : UpRow c m o c')
    (hs : Single (pair c.d m)) (he : send o = some s) : 1.65317 < s ∧ s < 1.65319 := by
  have ht := h.exactTime hs
  cases o with
  | none => contradiction
  | some t =>
    rw [on_some] at ht
    have hh : 1 + t = s := Option.some.inj he
    constructor <;> linarith

theorem UpRow.mask_eq (h : UpRow c m o c') : (send o).isSome = flag (pair c.d m) := by
  simpa only [send, Option.isSome_map, mask_drive] using h.fires

def Narrow (i : Input) : Prop :=
  ∀ s t, i.1 = some s → i.2 = some t →
    (1.65317 < s ∧ s < 1.65319) ∧ (1.65317 < t ∧ t < 1.65319)

theorem down_row (hc : Valid c) (h₁ : Arrives i.1) (h₂ : Arrives i.2)
    (ht : Narrow i) (hp : Small (pair c.d (mask i)) ∨ Joint (pair c.d (mask i))) :
    ∃ o c', Row c i o c' := by
  rcases hp with h|h
  · have hh : Close i := by
      intro s hs t he
      obtain ⟨hs',ht'⟩ := ht s t hs he
      rw [abs_le]
      constructor <;> linarith
    exact ⟨_,_,silent_row hc h₁ h₂ hh h⟩
  · obtain ⟨s,t,hs,ht'⟩ : ∃ s t, i.1 = some s ∧ i.2 = some t := by
      rcases i with ⟨_|s,_|t⟩ <;> simp [Joint, pair, mask, code] at h ⊢
    obtain ⟨s',t'⟩ := ht s t hs ht'
    have h₃ : 1.65317 < ageOrigin i.1 ∧ ageOrigin i.1 < 1.65319 := by rw [hs]; exact s'
    have h₄ : 1.65317 < ageOrigin i.2 ∧ ageOrigin i.2 < 1.65319 := by rw [ht']; exact t'
    obtain ⟨f,hf,hl,hr⟩ := joint_first hc.lo hc.hi (amp_nn _) (amp_nn _) (joint_sum h) h₃ h₄
    refine ⟨_,_, firing_row (slot_fire (f := f) hc h₁ h₂ hf (by linarith) ?_ ?_) (joint_flag h)⟩
    · rw [hs,on_some]; constructor <;> linarith
    · rw [ht',on_some]; constructor <;> linarith

end HiddenAction
