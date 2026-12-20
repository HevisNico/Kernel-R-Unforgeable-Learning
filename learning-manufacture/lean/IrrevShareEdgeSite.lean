import IrrevCapUpperConst

/-!
# The one-site calculation on an edgeless graph

"When does shared randomness change what a graph can hide?", section "Two comparisons for an
edgeless graph", "The one-site calculation":

> Use signs at a fixed site, suppressing the subscript. Write `F(x) = A x + B`, where one
> coefficient is zero and the other is `±1`. Set `r = E B²`, `a = E A`, `b = E B`, and
> `ξ = 1 - 2p`. Stationarity gives `μ = E X = ξ(a μ + b)`, so `b μ ≥ 0`. [...] The excess over
> `p` is `r(1/2 - p) - b μ / 2 ≤ r(1/2 - p)`. [...] The excess is at most `(1 - r)(1/2 - p)`.

At a site of an edgeless graph the map applied before the final flip is one of the four maps
`Bool → Bool`: the identity, the negation (permutations) or a constant (resets). A site is
described by a law `ρ₁` on these maps and a law `π₁` of its bit; in the stationary process the
four maps of consecutive steps are independent of the earlier frames.

## Definitions
* `ind e`: the indicator of `e`; `siteKernel ρ₁ p a c`: the law of the next bit `c` from `a`.
* `resetMass ρ₁ = r`: the probability of a reset.
* `excessNext ρ₁ π₁ p = Pr{X ≠ F(Y)} - Pr{Y ≠ F(X)}`: scoring the reverse step with the map `F`
  that produced `Y` (on the pair `(X, F, Y)`).
* `mismatchPrev ρ₁ π₁ p = Pr{X ≠ F₋(Y)}`: scoring with the map `F₋` that produced `X` from the
  previous frame `W` (on the three frames `W, X, Y`).

## Main results
* `sum_boolMap`: a sum over the four maps.
* `excessNext_eq`, `mismatchPrev_eq`: the identities of the paper,
  `excessNext = r (1/2 - p) - b μ / 2` and `mismatchPrev = p + (1 - r)(1/2 - p) - E[A₋ X Y] / 2`
  with `E[A₋ X Y] = ξ (a² + b ξ (1 - r) μ)`.
* `mul_sign_nonneg`: stationarity gives `b μ ≥ 0`.
* `excessNext_le`: `excessNext ≤ r (1/2 - p)`; `mismatchPrev_le`:
  `mismatchPrev - p ≤ (1 - r)(1/2 - p)`.
* `pairSite_logb_sub`, `pairSite_sub_tripleSite`: the site terms of the two log-likelihood
  comparisons (lifts) are `ℓ` times these excesses (`pairSite`, `tripleSite`: expectations at one
  site on two and on three frames).
-/

noncomputable section

namespace Irrev.Share.Edge

open Finset Irrev.Cap.Upper

/-- A sum over the four maps `Bool → Bool`: identity, negation and the two constants. -/
theorem sum_boolMap {M : Type*} [AddCommMonoid M] (F : (Bool → Bool) → M) :
    ∑ h, F h = F id + F not + F (fun _ => true) + F (fun _ => false) := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have e1 : (Equiv.boolArrowEquivProd Bool).symm (false, true) = id := by
    funext b; cases b <;> simp [Equiv.boolArrowEquivProd]
  have e2 : (Equiv.boolArrowEquivProd Bool).symm (true, false) = not := by
    funext b; cases b <;> simp [Equiv.boolArrowEquivProd]
  have e3 : (Equiv.boolArrowEquivProd Bool).symm (true, true) = fun _ => true := by
    funext b; cases b <;> simp [Equiv.boolArrowEquivProd]
  have e4 : (Equiv.boolArrowEquivProd Bool).symm (false, false) = fun _ => false := by
    funext b; cases b <;> simp [Equiv.boolArrowEquivProd]
  rw [e1, e2, e3, e4]
  abel

/-- The indicator of a Boolean, as a real number. -/
def ind (e : Bool) : ℝ := if e then 1 else 0

/-- The law of the next bit `c` of a site from its bit `a`: a map of law `ρ₁`, then a flip of
rate `p`. -/
def siteKernel (ρ₁ : (Bool → Bool) → ℝ) (p : ℝ) (a c : Bool) : ℝ :=
  ∑ h, ρ₁ h * flipProb p (xor (h a) c)

/-- The reset probability `r = E B²` of a law on maps. -/
def resetMass (ρ₁ : (Bool → Bool) → ℝ) : ℝ := ρ₁ (fun _ => true) + ρ₁ (fun _ => false)

/-- `Pr{X ≠ F(Y)} - Pr{Y ≠ F(X)}` on the pair `(X, F, Y)`: `X ∼ π₁`, `F ∼ ρ₁` independent,
`Y = F(X) ⊕ E`. -/
def excessNext (ρ₁ : (Bool → Bool) → ℝ) (π₁ : Bool → ℝ) (p : ℝ) : ℝ :=
  ∑ a, π₁ a * ∑ h, ρ₁ h *
    ∑ c, flipProb p (xor (h a) c) * (ind (xor (h c) a) - ind (xor (h a) c))

/-- `Pr{X ≠ F₋(Y)}` on three frames: `W ∼ π₁`, `F₋ ∼ ρ₁`, `X = F₋(W) ⊕ E₋`, then `Y` from `X`
through `siteKernel`. -/
def mismatchPrev (ρ₁ : (Bool → Bool) → ℝ) (π₁ : Bool → ℝ) (p : ℝ) : ℝ :=
  ∑ a, π₁ a * ∑ h, ρ₁ h * ∑ b, flipProb p (xor (h a) b) *
    ∑ c, siteKernel ρ₁ p b c * ind (xor (h c) b)

/-- The first identity: `excessNext = r/2 - b μ/2 - p r` in terms of the four masses. -/
theorem excessNext_eq (ρ₁ : (Bool → Bool) → ℝ) (π₁ : Bool → ℝ) (p : ℝ) :
    excessNext ρ₁ π₁ p = ρ₁ (fun _ => true) * π₁ false + ρ₁ (fun _ => false) * π₁ true -
      p * resetMass ρ₁ * (π₁ true + π₁ false) := by
  simp only [excessNext, resetMass, sum_boolMap, Fintype.sum_bool, ind, flipProb, id,
    Bool.not_true, Bool.not_false, Bool.xor_true, Bool.xor_false, Bool.true_xor, Bool.false_xor]
  simp
  ring

/-- The second identity: `mismatchPrev = p + (1 - r)(1/2 - p) - ξ (a² + b ξ (1 - r) μ) / 2`,
with `a = E A`, `b = E B`, `μ = E W`, `ξ = 1 - 2p`. -/
theorem mismatchPrev_eq (ρ₁ : (Bool → Bool) → ℝ) (π₁ : Bool → ℝ) (p : ℝ)
    (hρ : ρ₁ id + ρ₁ not + ρ₁ (fun _ => true) + ρ₁ (fun _ => false) = 1)
    (hπ : π₁ true + π₁ false = 1) :
    mismatchPrev ρ₁ π₁ p = p + (1 - resetMass ρ₁) * (1 / 2 - p) -
      (1 - 2 * p) / 2 * ((ρ₁ id - ρ₁ not) ^ 2 + (ρ₁ (fun _ => true) - ρ₁ (fun _ => false)) *
        (1 - 2 * p) * (1 - resetMass ρ₁) * (π₁ true - π₁ false)) := by
  simp only [mismatchPrev, resetMass, siteKernel, sum_boolMap, Fintype.sum_bool, ind, flipProb,
    id, Bool.not_true, Bool.not_false, Bool.xor_true, Bool.xor_false, Bool.true_xor,
    Bool.false_xor]
  simp
  generalize ρ₁ id = α at *
  generalize ρ₁ not = β at *
  generalize ρ₁ (fun _ => true) = γ at *
  generalize ρ₁ (fun _ => false) = δ at *
  generalize π₁ true = t at *
  generalize π₁ false = s at *
  obtain rfl : δ = 1 - α - β - γ := by linarith
  obtain rfl : s = 1 - t := by linarith
  ring

/-- Stationarity at a site: `μ (1 - ξ a) = ξ b`. -/
theorem stationary_sign (ρ₁ : (Bool → Bool) → ℝ) (π₁ : Bool → ℝ) (p : ℝ)
    (hρ : ρ₁ id + ρ₁ not + ρ₁ (fun _ => true) + ρ₁ (fun _ => false) = 1)
    (hπ : π₁ true + π₁ false = 1)
    (hst : ∑ a, π₁ a * siteKernel ρ₁ p a true = π₁ true) :
    (π₁ true - π₁ false) * (1 - (1 - 2 * p) * (ρ₁ id - ρ₁ not)) =
      (1 - 2 * p) * (ρ₁ (fun _ => true) - ρ₁ (fun _ => false)) := by
  simp only [siteKernel, sum_boolMap, Fintype.sum_bool, flipProb, id, Bool.not_true,
    Bool.not_false, Bool.xor_true] at hst
  simp at hst
  generalize ρ₁ id = α at *
  generalize ρ₁ not = β at *
  generalize ρ₁ (fun _ => true) = γ at *
  generalize ρ₁ (fun _ => false) = δ at *
  generalize π₁ true = t at *
  generalize π₁ false = s at *
  obtain rfl : δ = 1 - α - β - γ := by linarith
  obtain rfl : s = 1 - t := by linarith
  linear_combination (-2 : ℝ) * hst

/-- The hypotheses of the one-site calculation: laws `ρ₁` on maps and `π₁` on bits, `π₁`
stationary for `siteKernel ρ₁ p`. -/
structure SiteStat (ρ₁ : (Bool → Bool) → ℝ) (π₁ : Bool → ℝ) (p : ℝ) : Prop where
  map_nonneg : ∀ h, 0 ≤ ρ₁ h
  map_sum : ∑ h, ρ₁ h = 1
  bit_nonneg : ∀ a, 0 ≤ π₁ a
  bit_sum : ∑ a, π₁ a = 1
  stationary : ∀ c, ∑ a, π₁ a * siteKernel ρ₁ p a c = π₁ c

variable {ρ₁ : (Bool → Bool) → ℝ} {π₁ : Bool → ℝ} {p : ℝ}

theorem SiteStat.map_sum' (h : SiteStat ρ₁ π₁ p) :
    ρ₁ id + ρ₁ not + ρ₁ (fun _ => true) + ρ₁ (fun _ => false) = 1 := by
  rw [← sum_boolMap]; exact h.map_sum

theorem SiteStat.bit_sum' (h : SiteStat ρ₁ π₁ p) : π₁ true + π₁ false = 1 := by
  rw [← Fintype.sum_bool]; exact h.bit_sum

/-- Stationarity gives `b μ ≥ 0`: the mean of the resets and the mean bit have the same sign. -/
theorem mul_sign_nonneg (h : SiteStat ρ₁ π₁ p) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    0 ≤ (ρ₁ (fun _ => true) - ρ₁ (fun _ => false)) * (π₁ true - π₁ false) := by
  have key := stationary_sign ρ₁ π₁ p h.map_sum' h.bit_sum' (h.stationary true)
  have hρ := h.map_sum'
  have hα := h.map_nonneg id
  have hβ := h.map_nonneg not
  have hγ := h.map_nonneg (fun _ => true)
  have hδ := h.map_nonneg (fun _ => false)
  set ξ := 1 - 2 * p
  have hξ0 : 0 ≤ ξ := by simp only [ξ]; linarith
  have hξ1 : ξ < 1 := by simp only [ξ]; linarith
  have hpos : 0 < 1 - ξ * (ρ₁ id - ρ₁ not) := by
    have h1 : ξ * ρ₁ id ≤ ξ := by
      have : ρ₁ id ≤ 1 := by linarith
      nlinarith
    nlinarith [mul_nonneg hξ0 hβ]
  set b := ρ₁ (fun _ => true) - ρ₁ (fun _ => false)
  set μ := π₁ true - π₁ false
  have e : b * μ * (1 - ξ * (ρ₁ id - ρ₁ not)) = ξ * b ^ 2 := by
    linear_combination b * key
  by_contra hneg
  push Not at hneg
  have : b * μ * (1 - ξ * (ρ₁ id - ρ₁ not)) < 0 := mul_neg_of_neg_of_pos hneg hpos
  nlinarith [mul_nonneg hξ0 (sq_nonneg b)]

/-- **Scoring with the next map.** `Pr{X ≠ F(Y)} - Pr{Y ≠ F(X)} ≤ r (1/2 - p)`: a permutation is
its own inverse and costs nothing, a reset contributes `(r - b μ)/2`. -/
theorem excessNext_le (h : SiteStat ρ₁ π₁ p) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    excessNext ρ₁ π₁ p ≤ resetMass ρ₁ * (1 / 2 - p) := by
  have hs := mul_sign_nonneg h hp0 hp
  have hπ := h.bit_sum'
  rw [excessNext_eq, hπ]
  unfold resetMass
  have hs' : ρ₁ (fun _ => true) * π₁ false + ρ₁ (fun _ => false) * π₁ true =
      (ρ₁ (fun _ => true) + ρ₁ (fun _ => false)) / 2 -
        (ρ₁ (fun _ => true) - ρ₁ (fun _ => false)) * (π₁ true - π₁ false) / 2 := by
    have : π₁ false = 1 - π₁ true := by linarith
    rw [this]; ring
  rw [hs']
  nlinarith

/-- **Scoring with the previous map.** `Pr{X ≠ F₋(Y)} - p ≤ (1 - r)(1/2 - p)`: a reset costs
nothing, and `E[A₋ X Y] = ξ (a² + b ξ (1 - r) μ) ≥ 0`. -/
theorem mismatchPrev_le (h : SiteStat ρ₁ π₁ p) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    mismatchPrev ρ₁ π₁ p - p ≤ (1 - resetMass ρ₁) * (1 / 2 - p) := by
  have hs := mul_sign_nonneg h hp0 hp
  rw [mismatchPrev_eq ρ₁ π₁ p h.map_sum' h.bit_sum']
  have hr : 0 ≤ 1 - resetMass ρ₁ := by
    have := h.map_sum'
    have := h.map_nonneg id
    have := h.map_nonneg not
    unfold resetMass; linarith
  have hξ : 0 ≤ 1 - 2 * p := by linarith
  have h1 : 0 ≤ (ρ₁ (fun _ => true) - ρ₁ (fun _ => false)) * (1 - 2 * p) *
      (1 - resetMass ρ₁) * (π₁ true - π₁ false) := by
    have e : (ρ₁ (fun _ => true) - ρ₁ (fun _ => false)) * (1 - 2 * p) *
        (1 - resetMass ρ₁) * (π₁ true - π₁ false) =
        (1 - 2 * p) * (1 - resetMass ρ₁) *
          ((ρ₁ (fun _ => true) - ρ₁ (fun _ => false)) * (π₁ true - π₁ false)) := by ring
    rw [e]
    exact mul_nonneg (mul_nonneg hξ hr) hs
  have h2 : 0 ≤ (1 - 2 * p) / 2 * ((ρ₁ id - ρ₁ not) ^ 2 +
      (ρ₁ (fun _ => true) - ρ₁ (fun _ => false)) * (1 - 2 * p) * (1 - resetMass ρ₁) *
        (π₁ true - π₁ false)) :=
    mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) h1)
  linarith

/-! ## Expectations at one site and the two comparisons -/

/-- The expectation of `Φ(F, X, Y)` on the pair `(X, F, Y)` at one site. -/
def pairSite (ρ₁ : (Bool → Bool) → ℝ) (π₁ : Bool → ℝ) (p : ℝ)
    (Φ : (Bool → Bool) → Bool → Bool → ℝ) : ℝ :=
  ∑ a, π₁ a * ∑ h, ρ₁ h * ∑ c, flipProb p (xor (h a) c) * Φ h a c

/-- The expectation of `Θ(F₋, X, Y)` on three frames at one site. -/
def tripleSite (ρ₁ : (Bool → Bool) → ℝ) (π₁ : Bool → ℝ) (p : ℝ)
    (Θ : (Bool → Bool) → Bool → Bool → ℝ) : ℝ :=
  ∑ a, π₁ a * ∑ h, ρ₁ h * ∑ b, flipProb p (xor (h a) b) * ∑ c, siteKernel ρ₁ p b c * Θ h b c

/-- The log-likelihood ratio of the first comparison at one site:
`E[log₂ K^F_X(Y) - log₂ K^F_Y(X)] = ℓ (Pr{X ≠ F(Y)} - Pr{Y ≠ F(X)})`. -/
theorem pairSite_logb_sub (ρ₁ : (Bool → Bool) → ℝ) (π₁ : Bool → ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    pairSite ρ₁ π₁ p (fun h a c => Real.logb 2 (flipProb p (xor (h a) c)) -
      Real.logb 2 (flipProb p (xor (h c) a))) = logOdds p * excessNext ρ₁ π₁ p := by
  rw [logOdds_eq hp0 hp1]
  simp only [pairSite, excessNext, sum_boolMap, Fintype.sum_bool, ind, flipProb, id,
    Bool.not_true, Bool.not_false, Bool.xor_true, Bool.xor_false, Bool.true_xor, Bool.false_xor]
  simp
  ring

/-- The log-likelihoods of the second comparison at one site:
`E log₂ K^F_X(Y) - E log₂ K^{F₋}_Y(X) = ℓ (Pr{X ≠ F₋(Y)} - p)`. -/
theorem pairSite_sub_tripleSite (h : SiteStat ρ₁ π₁ p) (hp0 : 0 < p) (hp1 : p < 1) :
    pairSite ρ₁ π₁ p (fun h a c => Real.logb 2 (flipProb p (xor (h a) c))) -
      tripleSite ρ₁ π₁ p (fun h b c => Real.logb 2 (flipProb p (xor (h c) b))) =
      logOdds p * (mismatchPrev ρ₁ π₁ p - p) := by
  have hρ := h.map_sum'
  have hπ := h.bit_sum'
  rw [logOdds_eq hp0 hp1]
  simp only [pairSite, tripleSite, mismatchPrev, siteKernel, sum_boolMap, Fintype.sum_bool, ind,
    flipProb, id, Bool.not_true, Bool.not_false, Bool.xor_true, Bool.xor_false, Bool.true_xor,
    Bool.false_xor]
  simp
  generalize ρ₁ id = α at *
  generalize ρ₁ not = β at *
  generalize ρ₁ (fun _ => true) = γ at *
  generalize ρ₁ (fun _ => false) = δ at *
  generalize π₁ true = t at *
  generalize π₁ false = s at *
  generalize Real.logb 2 p = L₀
  generalize Real.logb 2 (1 - p) = L₁
  obtain rfl : δ = 1 - α - β - γ := by linarith
  obtain rfl : s = 1 - t := by linarith
  ring

end Irrev.Share.Edge
