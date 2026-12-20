import IrrevShareThm10Shift

/-!
# Signal budgets and the range of the quantities

"When does shared randomness change what a graph can hide?", section "Which budgets preserve the
geometric answer?":

> A *bit budget* supplies at most `⌊b_k⌋` independent fair bits at each step. An *entropy
> budget* permits any discrete `S` with `H_β(S) ≤ b_k` for a fixed `0 < β ≤ ∞`.

and the proof of Theorem 10: "Along infinitely many `k` the budget supplies `d` fair bits under
any of the stated prices."

The constructions of Theorem 10 use the image of `d` fair bits (`bitBudget d`); the optima are
taken under a budget `b_k ≥ d`. This module proves that a larger budget allows more signal laws
and so can only raise the four quantities, that the image of `d` fair bits has Rényi entropy at
most `d` at every order (so it is also allowed by the entropy budgets `H_β(S) ≤ b` for `b ≥ d`),
and that the quantities on one graph lie in fixed bounded intervals (fair coins, a system of
every class, give `0`). These are the facts the limits of Theorem 10 need beyond the finite
bounds.

## Main results
* `bitBudget_mono`, `bitBudget_natCast_mono`: `⌊a⌋ ≤ ⌊b⌋` fair bits; `d ≤ b` for `d ∈ ℕ`.
* `renyiEnt_le_of_bitBudget`, `renyiBudget_of_bitBudget`: a law whose atoms are multiples of
  `2^{-d}` has `H_β ≤ d` at every order `0 < β ≤ ∞`.
* `isSharedSystem_mono_budget`: shared systems under a budget are shared systems under every
  weaker budget.
* `isSharedSystem_coin`: fair coins at every site are a shared system under every budget that
  allows a constant signal.
* `asymSh_nonneg`, `asymSh_le_logb`, `asymSh_mono` and the same for `asymCoinSh`, `memSh`,
  `gapSh`, `predSh`: `0 ≤ F ≤ M` for a fixed `M`, and `F` grows with the budget.
-/

noncomputable section

open Finset
open scoped ENNReal

namespace Irrev.Share.Thm10

open Irrev Irrev.Cap Irrev.Network Irrev.Share.Mask

/-! ## Budgets -/

section Budget

/-- **Fewer fair bits are allowed by a larger bit budget.** -/
theorem bitBudget_mono {a b : ℝ} (h : ⌊a⌋₊ ≤ ⌊b⌋₊) {N : ℕ} {w : Fin N → ℝ}
    (hw : bitBudget a N w) : bitBudget b N w := by
  intro s
  obtain ⟨j, hj⟩ := hw s
  refine ⟨j * 2 ^ (⌊b⌋₊ - ⌊a⌋₊), ?_⟩
  have e : (2 : ℝ) ^ ⌊b⌋₊ = 2 ^ ⌊a⌋₊ * 2 ^ (⌊b⌋₊ - ⌊a⌋₊) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hj, e]
  push_cast
  rw [mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)]

/-- The image of `d` fair bits is allowed by every bit budget `b ≥ d`. -/
theorem bitBudget_natCast_mono {d : ℕ} {b : ℝ} (h : (d : ℝ) ≤ b) {N : ℕ} {w : Fin N → ℝ}
    (hw : bitBudget d N w) : bitBudget b N w :=
  bitBudget_mono (by rw [Nat.floor_natCast]; exact Nat.le_floor h) hw

/-- Every positive atom of a law allowed by the bit budget `d` is at least `2^{-d}`. -/
theorem le_of_bitBudget {d : ℕ} {N : ℕ} {w : Fin N → ℝ} (hw : bitBudget d N w) (s : Fin N)
    (hs : w s ≠ 0) : ((2 : ℝ) ^ d)⁻¹ ≤ w s := by
  obtain ⟨j, hj⟩ := hw s
  rw [Nat.floor_natCast] at hj
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact absurd (by rw [hj, h0, Nat.cast_zero, zero_div]) hs
    · exact h0
  rw [hj, inv_eq_one_div]
  gcongr
  exact_mod_cast hj1

/-- **The image of `d` fair bits has Rényi entropy at most `d` at every order.** If every atom
of a law is a multiple of `2^{-d}`, then `H_β ≤ d` for `0 < β ≤ ∞`. -/
theorem renyiEnt_le_of_bitBudget {d : ℕ} {N : ℕ} {w : Fin N → ℝ} (hw : IsLaw w)
    (hb : bitBudget d N w) {β : ℝ≥0∞} (hβ : β ≠ 0) : renyiEnt β w ≤ d := by
  set c : ℝ := ((2 : ℝ) ^ d)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hlc : Real.logb 2 c = -d := by
    rw [hc, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hge : ∀ s, w s ≠ 0 → c ≤ w s := le_of_bitBudget hb
  rcases order_cases hβ with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · -- order `∞`: the largest atom is at least `2^{-d}`
    rw [renyiEnt_top]
    obtain ⟨s, hs⟩ := Predict.law_exists_pos hw
    have h1 : c ≤ maxAtom w := (hge s hs.ne').trans (le_maxAtom w s)
    have h2 := Real.logb_le_logb_of_le one_lt_two hc0 h1
    linarith
  · -- order one: `-w log w ≤ d w` atom by atom
    rw [renyiEnt_one]
    unfold shannon
    have h : ∀ s, -(w s * Real.logb 2 (w s)) ≤ d * w s := by
      intro s
      by_cases hs : w s = 0
      · simp [hs]
      · have h2 := Real.logb_le_logb_of_le one_lt_two hc0 (hge s hs)
        have := hw.nonneg s
        nlinarith
    calc -∑ s, w s * Real.logb 2 (w s) = ∑ s, -(w s * Real.logb 2 (w s)) := by
          rw [sum_neg_distrib]
      _ ≤ ∑ s, d * w s := sum_le_sum fun s _ => h s
      _ = d := by rw [← mul_sum, hw.sum_eq_one, mul_one]
  · -- `0 < a < 1`: `∑ w^a ≤ c^{a-1}`
    rw [renyiEnt_ofReal ha0 ha1.ne]
    have h : ∀ s, w s ^ a ≤ c ^ (a - 1) * w s := by
      intro s
      by_cases hs : w s = 0
      · rw [hs, Real.zero_rpow ha0.ne', mul_zero]
      · have hpos : 0 < w s := lt_of_le_of_ne (hw.nonneg s) (Ne.symm hs)
        have e : w s ^ a = w s ^ (a - 1) * w s := by
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        rw [e]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hc0 (hge s hs) (by linarith)) hpos.le
    have hS : entSum a w ≤ c ^ (a - 1) := by
      unfold entSum
      calc ∑ s, w s ^ a ≤ ∑ s, c ^ (a - 1) * w s := sum_le_sum fun s _ => h s
        _ = c ^ (a - 1) := by rw [← mul_sum, hw.sum_eq_one, mul_one]
    have hS0 := entSum_pos hw a
    have hl := Real.logb_le_logb_of_le one_lt_two hS0 hS
    rw [Real.logb_rpow_eq_mul_logb_of_pos hc0, hlc] at hl
    have h1a : 0 < 1 - a := by linarith
    rw [inv_mul_le_iff₀ h1a]
    nlinarith
  · -- `a > 1`: `∑ w^a ≥ c^{a-1}`
    rw [renyiEnt_ofReal (by linarith) ha1.ne']
    have h : ∀ s, c ^ (a - 1) * w s ≤ w s ^ a := by
      intro s
      by_cases hs : w s = 0
      · rw [hs, Real.zero_rpow (by linarith), mul_zero]
      · have hpos : 0 < w s := lt_of_le_of_ne (hw.nonneg s) (Ne.symm hs)
        have e : w s ^ a = w s ^ (a - 1) * w s := by
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        rw [e]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hc0.le (hge s hs) (by linarith)) hpos.le
    have hS : c ^ (a - 1) ≤ entSum a w := by
      unfold entSum
      calc c ^ (a - 1) = ∑ s, c ^ (a - 1) * w s := by rw [← mul_sum, hw.sum_eq_one, mul_one]
        _ ≤ ∑ s, w s ^ a := sum_le_sum fun s _ => h s
    have hl := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hc0 _) hS
    rw [Real.logb_rpow_eq_mul_logb_of_pos hc0, hlc] at hl
    have h1a : 1 - a < 0 := by linarith
    have e : (1 - a)⁻¹ * Real.logb 2 (entSum a w) =
        -((a - 1)⁻¹ * Real.logb 2 (entSum a w)) := by
      rw [show (1 - a) = -(a - 1) by ring, inv_neg, neg_mul]
    rw [e, neg_le, le_inv_mul_iff₀ (by linarith)]
    nlinarith

/-- **The image of `d` fair bits is allowed by the entropy budgets** `H_β(S) ≤ b` for `b ≥ d`
and every order `0 < β ≤ ∞`. -/
theorem renyiBudget_of_bitBudget {d : ℕ} {b : ℝ} (h : (d : ℝ) ≤ b) {β : ℝ≥0∞} (hβ : β ≠ 0)
    {N : ℕ} {w : Fin N → ℝ} (hw : IsLaw w) (hb : bitBudget d N w) : renyiBudget β b N w :=
  (renyiEnt_le_of_bitBudget hw hb hβ).trans h

end Budget

/-! ## Shared systems under a weaker budget -/

section Systems

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ} {p : ℝ}
  {B B' : SignalBudget} {P : Config V → Config V → ℝ} {π : Config V → ℝ}

/-- A shared system under a budget is a shared system under every weaker budget. -/
theorem isSharedSystem_mono_budget (hB : ∀ N (w : Fin N → ℝ), IsLaw w → B N w → B' N w)
    (h : IsSharedSystem G R p B P π) : IsSharedSystem G R p B' P π := by
  obtain ⟨N, w, Pc, hw, hBw, hc, hP, hst⟩ := h
  exact ⟨N, w, Pc, hw, hB N w hw hBw, hc, hP, hst⟩

/-- Fair coins at every site (full renewal) are a shared system under every budget allowing a
constant signal. -/
theorem isSharedSystem_coin (G : SimpleGraph V) (R : ℕ) (hB : B 1 pointLaw) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : IsSharedSystem G R p B Upper.coinKernel uniformLaw :=
  isSharedSystem_of_isFlipSystem (Upper.isFlipSystem_coin G R hp0 hp1) hB

end Systems

/-! ## The quantities on one graph -/

section Quantities

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R k : ℕ} {p : ℝ}
  {B B' : SignalBudget}

theorem logb_one_div_nonneg (hp0 : 0 < p) (hp : p ≤ 1 / 2) : 0 ≤ Real.logb 2 (1 / p) :=
  Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hp0]; linarith)

/-! ### Time asymmetry with `Δ_k = 0` -/

theorem bddAbove_asymSh (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    BddAbove {σ | ∃ P π, IsSharedSystem G R p B P π ∧ Upper.obsError k P π = 0 ∧
      timeAsymmetry P π = σ} :=
  ⟨Real.logb 2 (1 / p), by
    rintro _ ⟨P, π, h, -, rfl⟩
    exact timeAsymmetry_le_of_isSharedSystem hp0 hp h⟩

theorem asymSh_nonneg (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hB : B 1 pointLaw) :
    0 ≤ asymSh G p B R k := by
  have h := le_asymSh hp0 hp (isSharedSystem_coin G R hB hp0.le (by linarith))
    (coinRecords_coin k).obsError_eq_zero
  rwa [timeAsymmetry_coin] at h

theorem asymSh_le_logb (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    asymSh G p B R k ≤ Real.logb 2 (1 / p) :=
  Real.sSup_le (by rintro _ ⟨P, π, h, -, rfl⟩; exact timeAsymmetry_le_of_isSharedSystem hp0 hp h)
    (logb_one_div_nonneg hp0 hp)

theorem asymSh_mono (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hB1 : B 1 pointLaw)
    (hB : ∀ N (w : Fin N → ℝ), IsLaw w → B N w → B' N w) :
    asymSh G p B R k ≤ asymSh G p B' R k :=
  csSup_le_csSup (bddAbove_asymSh hp0 hp)
    ⟨_, _, _, isSharedSystem_coin G R hB1 hp0.le (by linarith),
      (coinRecords_coin k).obsError_eq_zero, rfl⟩
    (by rintro _ ⟨P, π, h, h0, rfl⟩; exact ⟨P, π, isSharedSystem_mono_budget hB h, h0, rfl⟩)

/-! ### Time asymmetry with coin records -/

theorem bddAbove_asymCoinSh (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    BddAbove {σ | ∃ P π, IsSharedSystem G R p B P π ∧ CoinRecords k P π ∧
      timeAsymmetry P π = σ} :=
  ⟨Real.logb 2 (1 / p), by
    rintro _ ⟨P, π, h, -, rfl⟩
    exact timeAsymmetry_le_of_isSharedSystem hp0 hp h⟩

theorem asymCoinSh_nonneg (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hB : B 1 pointLaw) :
    0 ≤ asymCoinSh G p B R k := by
  have h := le_asymCoinSh hp0 hp (isSharedSystem_coin G R hB hp0.le (by linarith))
    (coinRecords_coin k)
  rwa [timeAsymmetry_coin] at h

theorem asymCoinSh_le_logb (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    asymCoinSh G p B R k ≤ Real.logb 2 (1 / p) :=
  Real.sSup_le (by rintro _ ⟨P, π, h, -, rfl⟩; exact timeAsymmetry_le_of_isSharedSystem hp0 hp h)
    (logb_one_div_nonneg hp0 hp)

theorem asymCoinSh_mono (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hB1 : B 1 pointLaw)
    (hB : ∀ N (w : Fin N → ℝ), IsLaw w → B N w → B' N w) :
    asymCoinSh G p B R k ≤ asymCoinSh G p B' R k :=
  csSup_le_csSup (bddAbove_asymCoinSh hp0 hp)
    ⟨_, _, _, isSharedSystem_coin G R hB1 hp0.le (by linarith), coinRecords_coin k, rfl⟩
    (by rintro _ ⟨P, π, h, hc, rfl⟩; exact ⟨P, π, isSharedSystem_mono_budget hB h, hc, rfl⟩)

/-! ### Memory -/

theorem bddAbove_memSh (hp0 : 0 < p) (hp1 : p < 1) :
    BddAbove {m₁ | ∃ P π, IsSharedSystem G R p B P π ∧ CoinRecords k P π ∧
      Upper.memoryRate P π = m₁} :=
  ⟨1, by
    rintro _ ⟨P, π, h, -, rfl⟩
    exact memoryRate_le_one_of_isSharedSystem hp0 hp1 h⟩

theorem memSh_nonneg (hp0 : 0 < p) (hp1 : p < 1) (hB : B 1 pointLaw) :
    0 ≤ memSh G p B R k := by
  have h := le_csSup (bddAbove_memSh (G := G) (R := R) (B := B) (k := k) hp0 hp1)
    ⟨_, _, isSharedSystem_coin G R hB hp0.le hp1.le, coinRecords_coin k, rfl⟩
  rwa [memoryRate_coin] at h

theorem memSh_mono (hp0 : 0 < p) (hp1 : p < 1) (hB1 : B 1 pointLaw)
    (hB : ∀ N (w : Fin N → ℝ), IsLaw w → B N w → B' N w) :
    memSh G p B R k ≤ memSh G p B' R k :=
  csSup_le_csSup (bddAbove_memSh hp0 hp1)
    ⟨_, _, _, isSharedSystem_coin G R hB1 hp0.le hp1.le, coinRecords_coin k, rfl⟩
    (by rintro _ ⟨P, π, h, hc, rfl⟩; exact ⟨P, π, isSharedSystem_mono_budget hB h, hc, rfl⟩)

/-! ### Entropy-rate ambiguity -/

theorem bddAbove_gapSh :
    BddAbove {d | ∃ P₁ π₁ P₂ π₂, IsSharedSystem G R p B P₁ π₁ ∧ IsSharedSystem G R p B P₂ π₂ ∧
      localData k P₁ π₁ = localData k P₂ π₂ ∧ |entropyRate P₁ π₁ - entropyRate P₂ π₂| = d} :=
  ⟨Upper.capOne p, by
    rintro _ ⟨P₁, π₁, P₂, π₂, h₁, h₂, -, rfl⟩
    exact Edge.abs_entropyRate_sub_le h₁ h₂⟩

theorem gapSh_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : B 1 pointLaw) :
    0 ≤ gapSh G p B R k := by
  have hc := isSharedSystem_coin G R hB hp0 hp1
  have h := le_csSup (bddAbove_gapSh (G := G) (R := R) (p := p) (B := B) (k := k))
    ⟨_, _, _, _, hc, hc, rfl, rfl⟩
  rwa [sub_self, abs_zero] at h

theorem gapSh_mono (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB1 : B 1 pointLaw)
    (hB : ∀ N (w : Fin N → ℝ), IsLaw w → B N w → B' N w) :
    gapSh G p B R k ≤ gapSh G p B' R k := by
  have hc := isSharedSystem_coin G R hB1 hp0 hp1
  exact csSup_le_csSup bddAbove_gapSh ⟨_, _, _, _, _, hc, hc, rfl, rfl⟩
    (by
      rintro _ ⟨P₁, π₁, P₂, π₂, h₁, h₂, hJ, rfl⟩
      exact ⟨P₁, π₁, P₂, π₂, isSharedSystem_mono_budget hB h₁,
        isSharedSystem_mono_budget hB h₂, hJ, rfl⟩)

/-! ### Prediction -/

theorem predSh_nonneg {α : ℝ≥0∞} : 0 ≤ predSh G p B R k α := ENNReal.toReal_nonneg

theorem predSh_mono [Nonempty V] (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {α : ℝ≥0∞} (hα : α ≠ 0)
    (hB : ∀ N (w : Fin N → ℝ), IsLaw w → B N w → B' N w) :
    predSh G p B R k α ≤ predSh G p B' R k α := by
  unfold predSh
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (predRisk_shared_le G R B' hp0 hp1 k hα)) ?_
  unfold predRisk
  exact minimaxRisk_mono fun s hs => isSharedSystem_mono_budget hB hs

end Quantities

end Irrev.Share.Thm10
