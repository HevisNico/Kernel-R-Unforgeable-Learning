import MemoryProbeParityUpper

/-! # Finite prediction game for the sensor (9)

The adversary receives the true configuration and the entire word. Its output
is fixed before the pin record is sampled. The reader receives only the resulting
word and pins. We evaluate a deterministic strategy at each site. This module
identifies the score against a fixed overwrite with the posterior expression
on the retained graph.
-/

noncomputable section

namespace MemoryProbe.Parity.Game

open Finset Real

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev Attack (V E : Type) := (V → State) → (E → State) → E → State
abbrev Reader (V E : Type) := V → Data V E → Prediction

def Legal (δ : ℝ) (A : Attack V E) : Prop :=
  ∀ x w, #(univ.filter fun e ↦ w e ≠ A x w e) ≤ ⌊δ * Fintype.card V⌋₊

def frame (src dst : E → V) (x : V → State) (z : E → Bool) (e : E) : State :=
  report (x (src e)) (x (dst e)) (z e)

def noiseLaw (η : ℝ) (z : E → Bool) : ℝ := ∏ e, noise η (z e)

def pinLaw (β : ℝ) (x : V → State) (t : V → Option State) : ℝ :=
  ∏ i, pin β (x i) (t i)

/-- The expected log gain of a site under a pair of strategies. -/
def payoff (src dst : E → V) (η β : ℝ) (R : Reader V E) (A : Attack V E) (v : V) : ℝ :=
  (∑ x : V → State, ∑ z : E → Bool, noiseLaw η z *
    ∑ t : V → Option State, pinLaw β x t *
      log (4 * (R v (A x (frame src dst x z), t)).q (x v))) /
        Fintype.card (V → State) / log 2

def erase (C : Finset E) : Attack V E :=
  fun _ w e ↦ if e ∈ C then (false, false) else w e

omit [DecidableEq V] in
theorem erase_legal (C : Finset E) {δ : ℝ} (hc : #C ≤ ⌊δ * Fintype.card V⌋₊) :
    Legal δ (erase (V := V) C) := by
  intro x w
  refine (card_le_card ?_).trans hc
  intro e he
  by_contra hn
  exact (mem_filter.mp he).2 (by simp [erase, hn])

abbrev Kept (C : Finset E) := {e // e ∉ C}

def trim (C : Finset E) {α : Type} (w : E → α) : Kept C → α := fun e ↦ w e.val

def pad (C : Finset E) (y : Data V (Kept C)) : Data V E :=
  (fun e ↦ if h : e ∉ C then y.1 ⟨e,h⟩ else (false,false), y.2)

variable (src dst : E → V) (C : Finset E)

omit [Fintype V] [DecidableEq V] in
private theorem trim_mass (η : ℝ) (x : V → State) (w : Kept C → State) :
    (∑ z : E → Bool, if trim C (frame src dst x z) = w then noiseLaw η z else 0) =
    ∏ e : Kept C, channel η (x (src e.val)) (x (dst e.val)) (w e) := by
  let f := fun (e : E) (b : Bool) ↦ if h : e ∉ C then
    (if report (x (src e)) (x (dst e)) b = w ⟨e,h⟩ then noise η b else 0) else noise η b
  have he (z : E → Bool) :
      (if trim C (frame src dst x z) = w then noiseLaw η z else 0) = ∏ e, f e (z e) := by
    split
    · rename_i h
      apply prod_congr rfl
      intro e _
      by_cases h' : e ∉ C
      · have ht : report (x (src e)) (x (dst e)) (z e) = w ⟨e,h'⟩ := congrFun h ⟨e,h'⟩
        simp only [f, dite_eq_left h', ite_eq_left ht]
      · simp only [f, dite_eq_right h']
    · rename_i h
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      symm
      apply prod_eq_zero (mem_univ i.val)
      have hh : report (x (src i.val)) (x (dst i.val)) (z i.val) ≠ w i := hi
      simp only [f, dite_eq_left i.property, ite_eq_right hh]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  have hs (e : E) : (∑ b, f e b) = if h : e ∉ C then
      channel η (x (src e)) (x (dst e)) (w ⟨e,h⟩) else 1 := by
    by_cases h : e ∉ C
    · simp only [f, dite_eq_left h, channel_eq]
    · simp only [f, dite_eq_right h, noise_sum]
  simp_rw [hs]
  rw [Fintype.prod_dite]
  simp

private theorem push_sum {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq γ]
    (T : α → γ) (p : α → ℝ) (f : γ → ℝ) :
    ∑ a, p a * f (T a) = ∑ b, (∑ a, if T a = b then p a else 0) * f b := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset γ))]
  simp only [Fintype.sum_ite_eq]

private theorem erase_fixed (η β : ℝ) (R : Reader V E) (v : V) (x : V → State) :
    (∑ z : E → Bool, noiseLaw η z * ∑ t : V → Option State, pinLaw β x t *
      log (4 * (R v (erase C x (frame src dst x z), t)).q (x v))) =
    ∑ y : Data V (Kept C), conditional (trim C src) (trim C dst) η β x y *
      log (4 * (R v (pad C y)).q (x v)) := by
  let f := fun w : Kept C → State ↦ ∑ t : V → Option State, pinLaw β x t *
    log (4 * (R v (pad C (w,t))).q (x v))
  have he (z : E → Bool) (t : V → Option State) :
      (erase C x (frame src dst x z), t) = pad C (trim C (frame src dst x z), t) := by
    refine Prod.ext (funext fun e ↦ ?_) rfl
    by_cases h : e ∈ C <;> simp [pad, erase, trim, h]
  simp_rw [he]
  rw [push_sum (fun z ↦ trim C (frame src dst x z)) (noiseLaw η) f]
  simp_rw [trim_mass]
  rw [Fintype.sum_prod_type]
  simp only [f, mul_sum, conditional, pinLaw, trim, mul_assoc]

omit [DecidableEq E] in
private theorem record_score {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (β : ℝ)
    (v : V) (y : Data V E) (r : Prediction) :
    (∑ x, conditional src dst η β x y * log (4 * r.q (x v))) /
        Fintype.card (V → State) / log 2 =
      weight src dst η β y * gain ((dataObs src dst y).posterior η v) r := by
  let o := dataObs src dst y
  let t := ∏ i, rate β (y.2 i)
  have he (x : V → State) :
      conditional src dst η β x y * log (4 * r.q (x v)) =
      o.likelihood η x * log (4 * r.q (x v)) * t := by
    rw [conditional_eq, mul_right_comm]
  simp_rw [he]
  rw [← sum_mul, push_sum (fun x ↦ x v) (o.likelihood η) (fun a ↦ log (4 * r.q a)),
    weight_eq, gain]
  have hm (a : State) : o.mass η v a = o.total η * o.posterior η v a := by
    by_cases h : o.total η = 0
    · have hle : o.mass η v a ≤ o.total η := by
        rw [← o.sum_mass η v]
        exact single_le_sum (fun i _ ↦ o.mass_nonneg h₀ h₁ v i) (mem_univ a)
      rw [h, zero_mul]
      exact le_antisymm (hle.trans h.le) (o.mass_nonneg h₀ h₁ v a)
    · rw [Observation.posterior, mul_div_cancel₀ _ h]
  change ((∑ a, o.mass η v a * log (4 * r.q a)) * t) /
    Fintype.card (V → State) / log 2 = _
  simp_rw [hm, mul_assoc (o.total η), ← mul_sum]
  unfold o t
  ring

/-- After a fixed cut the raw game value equals the expected score against
the retained-word posterior. No independence of the reader's site predictions
is required. -/
theorem erase_payoff {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (β : ℝ)
    (R : Reader V E) (v : V) :
    payoff src dst η β R (erase C) v =
      siteGain (trim C src) (trim C dst) η β v (fun y ↦ R v (pad C y)) := by
  unfold payoff
  simp_rw [erase_fixed]
  rw [sum_comm]
  unfold siteGain
  simp_rw [← record_score _ _ h₀ h₁]
  simp only [div_eq_mul_inv, ← sum_mul]

end MemoryProbe.Parity.Game
