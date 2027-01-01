import HiddenActionMain

/-!
# Infinite continuations and adaptive replay

Stream indices are slot numbers after training. The adaptive observer
receives only records from the replay phase, including all six dates.
-/

noncomputable section

namespace HiddenAction

open Letter

def Runs (x : Bool) (w : ℕ → Letter) (o : ℕ → Frame) (s : ℕ → Network) : Prop :=
  s 0 = memory x ∧ ∀ n, Trial (s n) (input (w n)) (o n) (s (n+1))

theorem forever (x : Bool) (w : ℕ → Letter) (o : ℕ → Frame) (s : ℕ → Network) :
    Runs x w o s ↔ (∀ n, s n = memory x) ∧ (∀ n, o n = record (dates x (w n))) := by
  constructor
  · intro h
    have H (n : ℕ) : s n = memory x := by
      induction n with
      | zero => exact h.1
      | succ n ih =>
        have r := h.2 n
        rw [ih] at r
        exact (trial_unique r (one_slot x (w n))).2
    refine ⟨H, fun n => ?_⟩
    have r := h.2 n
    rw [H n] at r
    exact (trial_unique r (one_slot x (w n))).1
  · rintro ⟨hs,ho⟩
    refine ⟨hs 0, fun n => ?_⟩
    rw [hs n, hs (n+1), ho n]
    exact one_slot x (w n)

theorem stream_exists (x : Bool) (w : ℕ → Letter) :
    Runs x w (fun n => record (dates x (w n))) (fun _ => memory x) :=
  ⟨rfl, fun n => one_slot x (w n)⟩

/-- A strategy can use every earlier named firing time and the slot number. -/
abbrev Observer := (n : ℕ) → (Fin n → Frame) → Lesson

def queries (choose : Observer) (o : ℕ → Frame) (n : ℕ) : Letter :=
  old (choose n (fun i => o i.val))

/-- The same infinite records are possible under either past, even when
the observer chooses the next lesson from the full preceding record. -/
theorem adaptive (choose : Observer) (o : ℕ → Frame) :
    (∃ s, Runs false (queries choose o) o s) ↔
    (∃ s, Runs true (queries choose o) o s) := by
  constructor
  · rintro ⟨s,h⟩
    have he := ((forever _ _ _ _).mp h).2
    exact ⟨fun _ => memory true, (forever _ _ _ _).mpr ⟨fun _ => rfl,he⟩⟩
  · rintro ⟨s,h⟩
    have he := ((forever _ _ _ _).mp h).2
    exact ⟨fun _ => memory false, (forever _ _ _ _).mpr ⟨fun _ => rfl,he⟩⟩

/-- Independent errors of 0.06 on each output preserve their order. -/
theorem robust_order {a b e f : ℝ} (h : a + 0.12 < b)
    (he : |e| ≤ 0.06) (hf : |f| ≤ 0.06) : a + e < b + f := by
  linarith only [h, (abs_le.mp he).2, (abs_le.mp hf).1]

end HiddenAction
