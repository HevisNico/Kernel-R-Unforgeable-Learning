import HiddenActionReplay
import HiddenActionCrossDates

/-!
# The common command

False selects abc on a copy, true selects acd. Command P sends those
masks left and right respectively. Q exchanges them. All external
arrivals in both cases are at time zero. Only the internal dates differ.
-/

noncomputable section

namespace HiddenAction

def switch (q : Bool) : Lines := if q then (first,both) else (both,first)
def command (q : Bool) : Stimulus := (switch q,switch (!q))

def early := date (charge 0 (gain 3) (gain 2) (1+fast) (1+slow))
def late := date (charge 0 (gain 2) (gain 3) (1+fast) (1+slow))

theorem early_time : 1.7304 < early ∧ early < 1.7306 :=
  (strong_first fast_time slow_time).2

theorem late_time : 1.8507 < late ∧ late < 1.8509 :=
  (weak_first fast_time slow_time).2

theorem gap : early + 0.1201 < late := by
  linarith only [early_time.2, late_time.1]

def onCommand (x q : Bool) : Trio ℝ :=
  ⟨if q then slow else fast, if q then fast else slow,
    if xor x q then early else late⟩

def choice (x q : Bool) : Six ℝ := (onCommand x q, onCommand x (!q))

private theorem swap_charge (a b s t : ℝ) : charge 0 a b s t = charge 0 b a t s := by
  funext u
  unfold charge
  ring

private theorem command_first (x q : Bool) :
    First (charge 0 (gain (finalR x).1) (gain (finalR x).2)
      (1+(onCommand x q).U) (1+(onCommand x q).V)) (onCommand x q).R := by
  have hw := (weak_first fast_time slow_time).1
  have hs := (strong_first fast_time slow_time).1
  cases x <;> cases q
  · exact hw
  · rw [swap_charge]; exact hs
  · exact hs
  · rw [swap_charge]; exact hw

theorem command_step (x q : Bool) :
    Step (learned x) (switch q) (emit (onCommand x q)) (learned x) := by
  have hu : 0.21 < (onCommand x q).U ∧ (onCommand x q).U < 0.66 := by
    simp only [onCommand]
    split <;> constructor <;> linarith [fast_time, slow_time]
  have hv : 0.21 < (onCommand x q).V ∧ (onCommand x q).V < 0.66 := by
    simp only [onCommand]
    split <;> constructor <;> linarith [fast_time, slow_time]
  have hr : 1.73 < (onCommand x q).R ∧ (onCommand x q).R < 1.86 := by
    simp only [onCommand]
    split <;> constructor <;> linarith [early_time, late_time]
  refine ⟨?_, ?_, output_slot x _ _ _ ?_ ?_ (command_first x q) (by linarith) ?_ ?_⟩
  · cases q
    · exact fast_slot
    · exact slow_slot first (.inl rfl)
  · cases q
    · exact slow_slot first (.inl rfl)
    · exact fast_slot
  all_goals constructor <;> linarith

theorem command_trial (x q : Bool) :
    Trial (memory x) (command q) (record (choice x q)) (memory x) :=
  ⟨command_step x q,command_step x (!q)⟩

/-- True means that the left output wins. False means that the right one wins. -/
def Wins (b : Bool) (t : Six ℝ) (margin : ℝ) : Prop :=
  if b then t.1.R + margin < t.2.R else t.2.R + margin < t.1.R

theorem winner (x q : Bool) : Wins (xor x q) (choice x q) 0.12 := by
  have hg : early + 0.12 < late := by linarith [gap]
  cases x <;> cases q <;> exact hg

theorem opposite (q : Bool) :
    Wins q (choice false q) 0.12 ∧ Wins (!q) (choice true q) 0.12 := by
  cases q
  · exact ⟨winner false false, winner true false⟩
  · exact ⟨winner false true, winner true true⟩

end HiddenAction
