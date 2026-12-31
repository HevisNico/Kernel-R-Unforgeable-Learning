import HiddenActionCrossODE
import HiddenActionSlot

/-!
# Admitted profiles and upward crossings in the slot relation

The actual firing alternative always uses a transverse first contact.
The profile extends the admission law to the right of that instant for
the purpose of the crossing test. The actual subsequent mode is FAST.
-/

noncomputable section

namespace HiddenAction

open Real Set Filter Topology Recovery

/-- The input terms for a main cell in READY with the outer gains fixed. -/
def admitted (c : Cell) (i : Input) (u : ℝ) : ℝ :=
  let p := pair c.d (mask i)
  amp p.1 * current (u - ageOrigin i.1) + amp p.2 * current (u - ageOrigin i.2)

private theorem origin_nn {a : Spike} (ha : On a (fun t => 0 ≤ t ∧ t ≤ 2)) :
    0 ≤ ageOrigin a := by
  cases a with
  | none => exact le_rfl
  | some t => exact (ha t rfl).1

variable {c c' : Cell} {i : Input} {o : Spike}

/-- The unique continuation with open admission and the same gains on
a finite interval, expressed as excess charge. -/
theorem Slot.ready (s : Slot c i o c') (T : ℝ) :
    Continuous (profile c i) ∧ profile c i 0 = c.x ∧
    (∀ u, HasDerivWithinAt (profile c i) (admitted c i u - profile c i u/2) (Ici u) u) ∧
    (∀ q : ℝ → ℝ, ContinuousOn q (Icc 0 T) → q 0 = c.x →
      (∀ u ∈ Ico 0 T, HasDerivWithinAt q (admitted c i u - q u/2) (Ici u) u) →
      EqOn q (profile c i) (Icc 0 T)) := by
  have ha := origin_nn s.arrival₁
  have hb := origin_nn s.arrival₂
  unfold profile admitted
  exact ⟨continuous_charge _ _ _ _ _, charge_initial _ _ _ ha hb, charge_ready _ _ _ _ _,
    fun _ hc h0 hd => charge_unique ha hb hc h0 hd⟩

private theorem live_or_zero {a : Spike} {f : ℝ} (n : ℕ) (ha : On a (fun t => Safe t f)) :
    amp (code n a.isSome) = 0 ∨ f - ageOrigin a < 1 := by
  cases a with
  | none => exact Or.inl rfl
  | some t =>
    right
    change f - t < 1
    linarith [(ha t rfl).pulse_live]

/-- At every emitted spike the READY continuation is strictly above
threshold immediately to the right, and strictly below to the left. -/
theorem Slot.crosses {f : ℝ} (s : Slot c i (some f) c') :
    First (profile c i) f ∧ (∀ᶠ u in 𝓝[>] f, 0.9 < profile c i u) := by
  have e := s.events
  generalize c'.x = x at e
  cases e with
  | fires _ hf left right =>
    refine ⟨hf, ?_⟩
    unfold profile at hf ⊢
    exact hf.upward s.start.lo s.start.hi (amp_nn _) (amp_nn _)
      (live_or_zero c.d.1 left) (live_or_zero c.d.2 right)

end HiddenAction
