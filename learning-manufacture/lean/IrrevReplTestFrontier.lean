import IrrevCapUpperConst

/-!
# A continuum of sharp constants: eq. (13) and the numerical examples

Note "What does the graph decide?", section "Which statistical tasks have a sharp graph law?"
(page 11) and the numbers of "A task with receiver side information" (page 14).

Write `S ⊆ ℝ²` for the attainable normalized pairs `(σ, M)` of a class of devices. The note uses
the movie bounds (3), `σ ≤ θ Γ`, `M ≤ θ min(C, 1/2)`, `σ + M ≤ θ (Γ + h)`, and the construction
(4) attaining `(θ Γ, θ min(h, C))`. The exponent of (11) for reversed and reset fractions
`a`, `b` is `a σ + b M`.

* `frontier_exponent`: eq. (13). If `0 ≤ b ≤ a`, every attainable pair satisfies `σ ≤ θ Γ`,
  `M ≤ θ C` and `σ + M ≤ θ (Γ + h)`, and `(θ Γ, θ min(h, C))` is attainable, then the largest
  exponent is `θ (a Γ + b min(h, C))`, via `a σ + b M = (a - b) σ + b (σ + M)`.
* `frontier_high_noise`: if `C ≤ h` the same holds for all `a, b ≥ 0` with value `θ (a Γ + b C)`.
* `frontier_endpoint`: at `a = 0`, with `M ≤ θ min(C, 1/2)` attained, the value is
  `θ b min(C, 1/2)`.
* `attained_feasible`: the pair (4) satisfies the bounds (3) whenever `h + C = 1`.
* `example_value`: for `p = 0.1`, `θ = 0.6`, `a = 1/2`, `b = 1/4`, eq. (13) lies in
  `[0.45073, 0.45075]` (the note: `0.45074`).
* `erasure_density_panels`, `erasure_density_movie`: for `p = 0.1`, `θ = 0.6`, `u = 0.25`,
  `θ C / u ∈ [1.27440, 1.27443]` and `θ min(C, 1/2) / u = 1.2` (the note: `1.2744`, `1.2000`).

The logarithms are bounded by integer power comparisons, e.g. `2^1054 ≤ 3^665`.
-/

noncomputable section

namespace Irrev.Repl.Test

open Irrev.Cap.Upper

/-! ## Eq. (13) -/

section Frontier

variable {S : Set (ℝ × ℝ)} {θ Γ h C a b : ℝ}

/-- **Eq. (13)**: for `0 ≤ b ≤ a` the largest exponent `a σ + b M` over the attainable pairs is
`θ (a Γ + b min(h, C))`. -/
theorem frontier_exponent (hb : 0 ≤ b) (hba : b ≤ a) (hσ : ∀ q ∈ S, q.1 ≤ θ * Γ)
    (hM : ∀ q ∈ S, q.2 ≤ θ * C) (hsum : ∀ q ∈ S, q.1 + q.2 ≤ θ * (Γ + h))
    (hatt : (θ * Γ, θ * min h C) ∈ S) :
    IsGreatest ((fun q : ℝ × ℝ => a * q.1 + b * q.2) '' S) (θ * (a * Γ + b * min h C)) := by
  refine ⟨⟨_, hatt, by simp only; ring⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (hσ q hq) (sub_nonneg.2 hba)
  have h1' := mul_le_mul_of_nonneg_left (hσ q hq) (hb.trans hba)
  have h2 := mul_le_mul_of_nonneg_left (hM q hq) hb
  have h3 := mul_le_mul_of_nonneg_left (hsum q hq) hb
  simp only
  rcases le_total h C with hhC | hCh
  · rw [min_eq_left hhC]
    nlinarith
  · rw [min_eq_right hCh]
    nlinarith

/-- At high noise (`C ≤ h`) the largest exponent is `θ (a Γ + b C)` for all `a, b ≥ 0`. -/
theorem frontier_high_noise (ha : 0 ≤ a) (hb : 0 ≤ b) (hCh : C ≤ h)
    (hσ : ∀ q ∈ S, q.1 ≤ θ * Γ) (hM : ∀ q ∈ S, q.2 ≤ θ * C)
    (hatt : (θ * Γ, θ * min h C) ∈ S) :
    IsGreatest ((fun q : ℝ × ℝ => a * q.1 + b * q.2) '' S) (θ * (a * Γ + b * C)) := by
  rw [min_eq_right hCh] at hatt
  refine ⟨⟨_, hatt, by simp only; ring⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (hσ q hq) ha
  have h2 := mul_le_mul_of_nonneg_left (hM q hq) hb
  simp only
  nlinarith

/-- The endpoint `a = 0`: with the memory optimum `θ min(C, 1/2)` attained, the largest exponent
is `θ b min(C, 1/2)`. -/
theorem frontier_endpoint (hb : 0 ≤ b) (hM : ∀ q ∈ S, q.2 ≤ θ * min C (1 / 2))
    (hatt : ∃ σ, (σ, θ * min C (1 / 2)) ∈ S) :
    IsGreatest ((fun q : ℝ × ℝ => 0 * q.1 + b * q.2) '' S) (θ * (b * min C (1 / 2))) := by
  obtain ⟨σ, hσ⟩ := hatt
  refine ⟨⟨_, hσ, by simp only; ring⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h2 := mul_le_mul_of_nonneg_left (hM q hq) hb
  simp only
  nlinarith

/-- The pair (4) is compatible with the bounds (3) when `h + C = 1` (as `h(p) + C_p = 1`). -/
theorem attained_feasible (hθ : 0 ≤ θ) (hhC : h + C = 1) :
    θ * min h C ≤ θ * min C (1 / 2) ∧ θ * Γ + θ * min h C ≤ θ * (Γ + h) := by
  constructor
  · refine mul_le_mul_of_nonneg_left (le_min (min_le_right _ _) ?_) hθ
    rcases le_total h C with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left h C) hθ]

theorem binEntBits_add_capOne (p : ℝ) : binEntBits p + capOne p = 1 := by
  unfold capOne; ring

end Frontier

/-! ## Numerical bounds -/

section Numerics

theorem le_logb_two_of_pow_le {x m k : ℕ} (hk : 0 < k) (h : 2 ^ m ≤ x ^ k) :
    (m : ℝ) / k ≤ Real.logb 2 x := by
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [zero_pow hk.ne'] at h
      exact absurd h (Nat.pow_pos (n := m) two_pos).not_ge
    · exact hx
  have h' : (2 : ℝ) ^ m ≤ (x : ℝ) ^ k := by exact_mod_cast h
  have := Real.logb_le_logb_of_le one_lt_two (by positivity) h'
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  rw [div_le_iff₀ (by exact_mod_cast hk)]
  linarith

theorem logb_two_le_of_le_pow {x m k : ℕ} (hx : 0 < x) (hk : 0 < k) (h : x ^ k ≤ 2 ^ m) :
    Real.logb 2 x ≤ (m : ℝ) / k := by
  have h' : (x : ℝ) ^ k ≤ (2 : ℝ) ^ m := by exact_mod_cast h
  have := Real.logb_le_logb_of_le one_lt_two (by positivity) h'
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  rw [le_div_iff₀ (by exact_mod_cast hk)]
  linarith

/-- `log₂ 3 ∈ [1054/665, 1539/971]`, from `2^1054 ≤ 3^665` and `3^971 ≤ 2^1539`. -/
theorem logb_two_three_bounds :
    (1054 : ℝ) / 665 ≤ Real.logb 2 3 ∧ Real.logb 2 3 ≤ 1539 / 971 := by
  have h1 := le_logb_two_of_pow_le (x := 3) (m := 1054) (k := 665) (by norm_num)
    (by decide +kernel)
  have h2 := logb_two_le_of_le_pow (x := 3) (m := 1539) (k := 971) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- `log₂ 5 ∈ [1832/789, 1493/643]`, from `2^1832 ≤ 5^789` and `5^643 ≤ 2^1493`. -/
theorem logb_two_five_bounds :
    (1832 : ℝ) / 789 ≤ Real.logb 2 5 ∧ Real.logb 2 5 ≤ 1493 / 643 := by
  have h1 := le_logb_two_of_pow_le (x := 5) (m := 1832) (k := 789) (by norm_num)
    (by decide +kernel)
  have h2 := logb_two_le_of_le_pow (x := 5) (m := 1493) (k := 643) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

theorem logb_two_ten : Real.logb 2 10 = 1 + Real.logb 2 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_self_eq_one one_lt_two]

theorem logb_two_nine : Real.logb 2 9 = 2 * Real.logb 2 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.logb_pow]
  norm_num

/-- `h(0.1) = 1 + log₂ 5 - (9/5) log₂ 3`. -/
theorem binEntBits_tenth : binEntBits (1 / 10) = 1 + Real.logb 2 5 - 9 / 5 * Real.logb 2 3 := by
  rw [binEntBits_eq, show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num, one_div, Real.logb_inv,
    Real.logb_div (by norm_num) (by norm_num), logb_two_ten, logb_two_nine]
  ring

/-- `Γ_{0.1} = (2/5) log₂ 9 = (4/5) log₂ 3`. -/
theorem asymConst_tenth : asymConst (1 / 10) = 4 / 5 * Real.logb 2 3 := by
  unfold asymConst logOdds
  rw [show ((1 : ℝ) - 1 / 10) / (1 / 10) = 9 by norm_num, logb_two_nine]
  ring

theorem binEntBits_tenth_lt_half : binEntBits (1 / 10) < 1 / 2 := by
  rw [binEntBits_tenth]
  have h3 := logb_two_three_bounds
  have h5 := logb_two_five_bounds
  linarith [h3.1, h5.2]

/-- At `p = 0.1` the noise is low: `min(h, C) = h` and `min(C, 1/2) = 1/2`. -/
theorem min_tenth : min (binEntBits (1 / 10)) (capOne (1 / 10)) = binEntBits (1 / 10) ∧
    min (capOne (1 / 10)) (1 / 2) = 1 / 2 := by
  have h := binEntBits_tenth_lt_half
  constructor
  · exact min_eq_left (by unfold capOne; linarith)
  · exact min_eq_right (by unfold capOne; linarith)

/-- **The example of page 11**: `p = 0.1`, `θ = 0.6`, half of the transitions reversed and one
quarter reset give `θ (a Γ + b min(h, C)) ∈ [0.45073, 0.45075]`. -/
theorem example_value :
    0.45073 ≤ 0.6 * (1 / 2 * asymConst (1 / 10) +
        1 / 4 * min (binEntBits (1 / 10)) (capOne (1 / 10))) ∧
      0.6 * (1 / 2 * asymConst (1 / 10) +
        1 / 4 * min (binEntBits (1 / 10)) (capOne (1 / 10))) ≤ 0.45075 := by
  rw [min_tenth.1, asymConst_tenth, binEntBits_tenth]
  have h3 := logb_two_three_bounds
  have h5 := logb_two_five_bounds
  constructor <;> norm_num <;> nlinarith [h3.1, h3.2, h5.1, h5.2]

/-- **Page 14, panels and pairs rows**: `θ C / u ∈ [1.27440, 1.27443]` at `p = 0.1`, `θ = 0.6`,
`u = 0.25` (the note: `1.2744` recoverable source bits per vertex). -/
theorem erasure_density_panels :
    1.27440 ≤ 0.6 * capOne (1 / 10) / 0.25 ∧ 0.6 * capOne (1 / 10) / 0.25 ≤ 1.27443 := by
  unfold capOne
  rw [binEntBits_tenth]
  have h3 := logb_two_three_bounds
  have h5 := logb_two_five_bounds
  constructor <;> norm_num <;> nlinarith [h3.1, h3.2, h5.1, h5.2]

/-- **Page 14, split-movie row**: `θ min(C, 1/2) / u = 1.2` at `p = 0.1`, `θ = 0.6`,
`u = 0.25`. -/
theorem erasure_density_movie : 0.6 * min (capOne (1 / 10)) (1 / 2) / 0.25 = 1.2 := by
  rw [min_tenth.2]
  norm_num

end Numerics

end Irrev.Repl.Test
