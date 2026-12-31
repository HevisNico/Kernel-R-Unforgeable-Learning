import MemoryProbeParityPosterior
import Mathlib.Tactic.FieldSimp

/-! # The finite data law after cutting bridges

The retained edges are indexed by E, with either orientation. The observation
consists of the word and a pin record. Each record entry is empty with probability
1−β and otherwise gives the true two-bit state. The sum over all observations
includes impossible words, with zero weight.
-/

noncomputable section

namespace MemoryProbe.Parity

open Finset

abbrev Data (V E : Type) := (E → State) × (V → Option State)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def dataObs (src dst : E → V) (y : Data V E) : Observation V E :=
  ⟨src, dst, y.1, y.2⟩

/-- Pin factor without the compatibility indicator. -/
def rate (β : ℝ) (r : Option State) : ℝ := if r = none then 1 - β else β

/-- Pin law given the state at a vertex. -/
def pin (β : ℝ) (x : State) (r : Option State) : ℝ :=
  if r = none ∨ r = some x then rate β r else 0

def seen (r : Option State) : ℝ := if r = none then 0 else 1

private theorem pin_sum (β : ℝ) (x : State) : ∑ r, pin β x r = 1 := by
  rw [Fintype.sum_option]
  simp [pin, rate]

private theorem seen_sum (β : ℝ) (x : State) : ∑ r, pin β x r * seen r = β := by
  rw [Fintype.sum_option]
  simp [pin, rate, seen]

/-- Joint probability of the retained word and the pins, conditional on x. -/
def conditional (src dst : E → V) (η β : ℝ) (x : V → State) (y : Data V E) : ℝ :=
  (∏ e, channel η (x (src e)) (x (dst e)) (y.1 e)) * ∏ i, pin β (x i) (y.2 i)

/-- Marginal probability of a record under the uniform prior. -/
def weight (src dst : E → V) (η β : ℝ) (y : Data V E) : ℝ :=
  (∑ x, conditional src dst η β x y) / Fintype.card (V → State)

variable (src dst : E → V)

omit [DecidableEq V] [DecidableEq E] in
theorem conditional_eq (η β : ℝ) (x : V → State) (y : Data V E) :
    conditional src dst η β x y =
      (dataObs src dst y).likelihood η x * ∏ i, rate β (y.2 i) := by
  unfold conditional Observation.likelihood dataObs
  rw [mul_assoc, ← prod_mul_distrib]
  simp [pin, ite_mul]

omit [DecidableEq E] in
theorem weight_eq (η β : ℝ) (y : Data V E) :
    weight src dst η β y = (dataObs src dst y).total η *
      (∏ i, rate β (y.2 i)) / Fintype.card (V → State) := by
  simp only [weight, conditional_eq, Observation.total, sum_mul]

omit [DecidableEq E] in
theorem weight_nonneg {η β : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (y : Data V E) : 0 ≤ weight src dst η β y := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  refine mul_nonneg (prod_nonneg fun e _ ↦ ite_nonneg (noise_nonneg h₀ h₁ _) le_rfl) ?_
  exact prod_nonneg fun _ _ ↦ ite_nonneg (ite_nonneg (sub_nonneg.mpr hb') hb) le_rfl

omit [Fintype V] [DecidableEq V] in
private theorem word_sum (η : ℝ) (x : V → State) :
    (∑ w : E → State, ∏ e, channel η (x (src e)) (x (dst e)) (w e)) = 1 := by
  rw [← Fintype.prod_sum (fun e a ↦ channel η (x (src e)) (x (dst e)) a)]
  simp [channel_sum]

private theorem record_sum (β : ℝ) (x : V → State) :
    (∑ r : V → Option State, ∏ i, pin β (x i) (r i)) = 1 := by
  rw [← Fintype.prod_sum (fun i a ↦ pin β (x i) a)]
  simp only [pin_sum, prod_const_one]

private theorem record_seen (β : ℝ) (x : V → State) (v : V) :
    (∑ r : V → Option State, (∏ i, pin β (x i) (r i)) * seen (r v)) = β := by
  let f := fun (i : V) (a : Option State) ↦ pin β (x i) a * (if i = v then seen a else 1)
  have he (r : V → Option State) :
      (∏ i, pin β (x i) (r i)) * seen (r v) = ∏ i, f i (r i) := by
    simp only [f, prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  have hi (i : V) : (∑ a, f i a) = if i = v then β else 1 := by
    by_cases h : i = v
    · simp only [f, h, ite_true, seen_sum]
    · simp only [f, ite_eq_right h, mul_one, pin_sum]
  simp_rw [hi]
  simp

theorem conditional_sum (η β : ℝ) (x : V → State) :
    ∑ y, conditional src dst η β x y = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [conditional, ← mul_sum, record_sum, mul_one, word_sum]

theorem conditional_seen (η β : ℝ) (x : V → State) (v : V) :
    ∑ y, conditional src dst η β x y * seen (y.2 v) = β := by
  rw [Fintype.sum_prod_type]
  simp only [conditional, mul_assoc, ← mul_sum, record_seen, ← sum_mul, word_sum, one_mul]

theorem weight_sum (η β : ℝ) : ∑ y, weight src dst η β y = 1 := by
  unfold weight
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have h : (0 : ℝ) < Fintype.card (V → State) := by positivity
  simp only [conditional_sum, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_inv_cancel₀ h.ne']

/-- Exact pin marginal. The upper bound will need only a union bound from here. -/
theorem weight_seen (η β : ℝ) (v : V) :
    ∑ y, weight src dst η β y * seen (y.2 v) = β := by
  simp only [weight, div_mul_eq_mul_div, sum_mul]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  simp only [conditional_seen, sum_const, card_univ, nsmul_eq_mul]
  have h : (0 : ℝ) < Fintype.card (V → State) := by positivity
  field_simp

end MemoryProbe.Parity
