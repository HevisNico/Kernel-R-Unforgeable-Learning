import HiddenActionTraining

/-!
# Why all five old letters agree

The dates are defined without a history argument. Each old lesson now
excites the two upstream cells equally. At their common arrival date,
swapping the two output gains leaves the entire profile unchanged.
-/

noncomputable section

namespace HiddenAction

open Lesson

def emit (t : Trio ℝ) : Record := t.map some
def record (t : Six ℝ) : Frame := (emit t.1,emit t.2)

def fast := stamp 0 (gain 3 + gain 3)
def slow := stamp 0 (gain 3)

theorem fast_time : 0.21968 < fast ∧ fast < 0.21970 := by
  have H := sync_first (le_refl 0) (by norm_num)
    (add_nonneg (gain_pos 3).le (gain_pos 3).le) (le_refl 0) (by norm_num)
    (by norm_num) (by norm_num) double_bounds
  rw [zero_add,zero_add] at H
  exact H.2

theorem slow_time : 0.65317 < slow ∧ slow < 0.65319 := by
  have H := sync_first (le_refl 0) (by norm_num)
    (gain_pos 3).le (le_refl 0) (by norm_num) (by norm_num) (by norm_num) single_bounds
  rw [zero_add,zero_add] at H
  exact H.2

def grown : Cell := rest (3,3)

theorem grown_valid : Valid grown := valid_rest (by decide)

theorem fast_slot : Slot grown (drive both) (some fast) grown :=
  (slot_drive (m := both) grown_valid (S := gain 3 + gain 3) rfl
    (by norm_num) (by norm_num) (by norm_num) double_bounds).1

theorem slow_slot (m : Mask) (hm : m = first ∨ m = last) :
    Slot grown (drive m) (some slow) grown := by
  have hp : Single (pair grown.d m) := by rcases hm with rfl|rfl <;> decide
  exact (slot_drive grown_valid (single_sum hp) (by norm_num)
    (by norm_num) (by norm_num) single_bounds).1

def common (a : Lesson) := if a = E then fast else slow
def readout (t : ℝ) := date (sync 0 (gain 2 + gain 3) (1 + t))
def ordinary (a : Lesson) : Trio ℝ := ⟨common a, common a, readout (common a)⟩

theorem common_time (a : Lesson) : 0 ≤ common a ∧ common a ≤ 1 := by
  unfold common
  split <;> constructor <;> linarith [fast_time,slow_time]

theorem old_up (a : Lesson) :
    Slot grown (drive (lines a).1) (some (common a)) grown ∧
    Slot grown (drive (lines a).2) (some (common a)) grown := by
  cases a with
  | E => exact ⟨fast_slot,fast_slot⟩
  | A => exact ⟨slow_slot first (.inl rfl),slow_slot first (.inl rfl)⟩
  | B => exact ⟨slow_slot first (.inl rfl),slow_slot last (.inr rfl)⟩
  | C => exact ⟨slow_slot last (.inr rfl),slow_slot first (.inl rfl)⟩
  | D => exact ⟨slow_slot last (.inr rfl),slow_slot last (.inr rfl)⟩

def outputCell (x : Bool) : Cell := rest (finalR x)

theorem output_valid (x : Bool) : Valid (outputCell x) := by
  apply valid_rest
  cases x <;> decide

theorem output_profile (x : Bool) (u v : ℝ) :
    profile (outputCell x) (links (some u) (some v)) =
      charge 0 (gain (finalR x).1) (gain (finalR x).2) (1+u) (1+v) := by
  cases x <;> rfl

theorem output_slot (x : Bool) (u v f : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hf : First (charge 0 (gain (finalR x).1) (gain (finalR x).2) (1+u) (1+v)) f)
    (ht : f ≤ 3) (lu : 0.04 < f - (1+u) ∧ f - (1+u) < 1)
    (lv : 0.04 < f - (1+v) ∧ f - (1+v) < 1) :
    Slot (outputCell x) (links (some u) (some v)) (some f) (outputCell x) := by
  refine slot_fire (output_valid x) ?_ ?_ ?_ ht ((on_some (1+u) _).mpr lu)
    ((on_some (1+v) _).mpr lv)
  · refine (on_some (1+u) _).mpr ?_; constructor <;> linarith
  · refine (on_some (1+v) _).mpr ?_; constructor <;> linarith
  · rw [output_profile]
    exact hf

theorem old_output (x : Bool) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    Slot (outputCell x) (links (some t) (some t)) (some (readout t)) (outputCell x) := by
  have he := sync_first (le_refl 0) (by norm_num)
    (add_nonneg (gain_pos 2).le (gain_pos 3).le) (show 0 ≤ 1+t by linarith)
    (by norm_num) (by norm_num) (by norm_num) joint_bounds
  have hb : 1+t+0.306 < readout t ∧ readout t < 1+t+0.310 := he.2
  have age : 0.04 < readout t - (1+t) ∧ readout t - (1+t) < 1 := by constructor <;> linarith
  apply output_slot _ _ _ _ ht ht _ (by linarith) age age
  rw [merge_charge]
  have eg : gain (finalR x).1 + gain (finalR x).2 = gain 2 + gain 3 := by
    cases x
    · rfl
    · exact add_comm _ _
  rw [eg]
  exact he.1

theorem replay (x : Bool) (a : Lesson) :
    Step (learned x) (lines a) (emit (ordinary a)) (learned x) :=
  ⟨(old_up a).1,(old_up a).2,old_output x _ (common_time a)⟩

end HiddenAction
