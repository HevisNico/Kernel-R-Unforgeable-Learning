import HiddenActionSilent

/-! # Synchronous inputs and their absolute first firing dates -/

noncomputable section

namespace HiddenAction

def total (p : Dose) : ℝ := amp p.1 + amp p.2

theorem single_sum {p : Dose} (h : Single p) : total p = gain 3 := by
  rcases h with rfl|rfl <;> norm_num [total, amp]

theorem mixed_sum {p : Dose} (h : Mixed p) : total p = gain 3 + gain 0 := by
  rcases h with rfl|rfl <;> norm_num [total, amp, add_comm]

theorem joint_sum {p : Dose} (h : Joint p) : total p = gain 2 + gain 3 := by
  rcases h with rfl|rfl <;> norm_num [total, amp, add_comm]

def sync (x S t : ℝ) : ℝ → ℝ := charge x S 0 t t

theorem merge_charge (x a b t : ℝ) : charge x a b t t = sync x (a+b) t := by
  funext u
  unfold sync charge
  ring

def stamp (x S : ℝ) := date (sync x S 0)

/-- The endpoint inequalities allow the initial excess to be nonzero. -/
theorem sync_first {x S t l r : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.000001)
    (hs : 0 ≤ S) (ht : 0 ≤ t) (hl : 0 ≤ l) (hlt : l < r) (hr : r ≤ 1)
    (hp : 0.000001 + S * h l < 0.9 ∧ 0.9 < S * h r) :
    First (sync x S t) (date (sync x S t)) ∧
    t + l < date (sync x S t) ∧ date (sync x S t) < t + r := by
  refine charge_first hx hs le_rfl (add_nonneg ht hl) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
  · rw [add_sub_cancel_left, zero_mul, add_zero]
    exact (add_le_add_left hx' _).trans_lt hp.1
  · rw [add_sub_cancel_left, zero_mul, add_zero]
    exact hp.2

theorem drive_time (m : Mask) : Arrives (drive m).1 ∧ Arrives (drive m).2 ∧ Close (drive m) := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [drive, Arrives, Close]

theorem drive_profile (c : Cell) (m : Mask) :
    profile c (drive m) = sync c.x (total (pair c.d m)) 0 := by
  have ht : ageOrigin (drive m).1 = 0 ∧ ageOrigin (drive m).2 = 0 := by
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> exact ⟨rfl,rfl⟩
  unfold profile
  rw [mask_drive, ht.1, ht.2]
  exact merge_charge _ _ _ _

theorem slot_drive {c : Cell} {m : Mask} {S l r : ℝ} (hc : Valid c)
    (hs : total (pair c.d m) = S) (hl : 0.04 ≤ l) (hlt : l < r) (hr : r ≤ 1)
    (hp : 0.000001 + S * h l < 0.9 ∧ 0.9 < S * h r) :
    Slot c (drive m) (some (stamp c.x S)) (rest c.d) ∧
    l < stamp c.x S ∧ stamp c.x S < r := by
  have hS : 0 ≤ S := hs ▸ add_nonneg (amp_nn _) (amp_nn _)
  have he := sync_first hc.lo hc.hi hS (le_refl 0) (by linarith) hlt hr hp
  rw [zero_add, zero_add] at he
  have hl' : l < stamp c.x S := he.2.1
  have hr' : stamp c.x S < r := he.2.2
  have hage : 0.04 < stamp c.x S - 0 ∧ stamp c.x S - 0 < 1 := by
    rw [sub_zero]; exact ⟨hl.trans_lt hl', hr'.trans_le hr⟩
  have ages (b : Bool) : On (if b then some 0 else none)
      (fun t => 0.04 < stamp c.x S - t ∧ stamp c.x S - t < 1) := by
    cases b
    · exact on_none _
    · exact (on_some _ _).mpr hage
  refine ⟨slot_fire hc (drive_time m).1 (drive_time m).2.1 ?_
    (by linarith) (ages m.1) (ages m.2), hl', hr'⟩
  rw [drive_profile, hs]
  exact he.1

end HiddenAction
