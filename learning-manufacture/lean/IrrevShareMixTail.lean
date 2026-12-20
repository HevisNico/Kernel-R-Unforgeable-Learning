import IrrevCapRenyi

/-! # A tiny tail: Lemma 9, paying for a wrong prediction, one predictor for both parts

`shared.tex`, section "Predicting when the source has a tiny tail" (`q_α = α/(α-1)`,
`q_∞ = 1`, `u_β = min {1, β}`):

> **Lemma 9.** If `H_β(S) ≤ h`, then `h_* ≤ h` and, for all sufficiently small `h`,
> `τ = 1 - π_* ≤ c_β h^{1/u_β}` for a constant depending only on `β`.
> *Proof.* Monotonicity gives `h_* ≤ h`, whence `τ ≤ (ln 2) h`. For `β < 1`, collecting the tail
> into one atom gives `2^{(1-β)h} ≥ (1-τ)^β + τ^β ≥ 1 - τ + τ^β`. For small `τ`,
> `τ^β - τ ≥ τ^β/2`. This proves the claim.
>
> One predictor for both parts. [...] predict by `Q̃_x = (Q_x + U_V)/2`. [...] Write
> `P_x = (1-τ) P_x^* + τ P_x'` [...] The quantity `2^{D_α(P ‖ Q)/q_α}` is the `L^α(Q)` norm of
> `P/Q`, also at infinity. By the triangle inequality and bounding a sum by twice its larger
> term, `D_α(P_x ‖ Q̃_x) ≤ 1 + q_α + max {|M| C_α + r h_*, n C_α + q_α log τ}`.

and section "Paying for a wrong prediction":

> At `x = 0` the laws are all translates of `ν = (1-w) U_V + w μ`. Since `ν ≥ w μ`, the power sum
> or largest atom gives `H_α(ν) ≤ H_α(μ) + q_α log(1/w)` for `α > 1`.

## Definitions
* `qExp α`: `q_α = α/(α-1)` for `1 < α < ∞`, `q_∞ = 1`.

## Main results
* `negLogb_maxAtom_le_renyiEnt`: `-log max w ≤ H_β(w)` at every order (monotonicity in the
  order down to `∞`).
* `lemma9_maxAtom`: **Lemma 9**, every order: `H_β(w) ≤ h` gives `h_* ≤ h` and
  `τ ≤ (ln 2) h` (the case `u_β = 1`, with `c_β = ln 2`).
* `lemma9_tail`, `lemma9_tail_root`: **Lemma 9** for `0 < β < 1`, with explicit constants: if
  `H_β(w) ≤ h` and `(ln 2) h ≤ 2^{-1/(1-β)}`, then `τ^β ≤ 4 (1-β) (ln 2) h`, so
  `τ ≤ (4 (1-β) ln 2)^{1/β} h^{1/β}`.
* `renyiEnt_le_of_mul_le`, `renyiEnt_mixUnif_le`: **paying for a wrong prediction**, if
  `ν ≥ w μ` then `H_α(ν) ≤ H_α(μ) + q_α log(1/w)` for `1 < α ≤ ∞`; in particular for
  `ν = (1-w) U + w μ`.
* `renyiDivReal_le_of_ref_ge`: `D_α(μ ‖ ν') ≤ D_α(μ ‖ ν) + log(1/c)` when `ν' ≥ c ν`
  (`1 < α ≤ ∞`); with `c = 1/2` this is the `+1` of mixing the predictor with `U`.
* `renyiDivReal_mix_le_triangle`: **the `L^α` triangle step of "One predictor for both parts"**:
  for `P = (1-τ) P₁ + τ P₂` with `0 < τ ≤ 1`, `Q̃ = (Q + U)/2` with `U > 0`, and `1 < α ≤ ∞`,
  `D_α(P ‖ Q̃) ≤ 1 + q_α + max (D_α(P₁ ‖ Q), D_α(P₂ ‖ U) + q_α log τ)`.
  (For `τ = 0` the paper's convention `log 0 = -∞` drops the second term; that case is
  `renyiDivReal_le_of_ref_ge` with `c = 1/2`.)
-/

noncomputable section

namespace Irrev.Share.Mix

open Finset Real Irrev Irrev.Cap
open scoped ENNReal

variable {Ω : Type*} [Fintype Ω]

/-! ## The orders above one -/

/-- `q_α = α/(α-1)` for `1 < α < ∞`, and `q_∞ = 1`. -/
def qExp (α : ℝ≥0∞) : ℝ := if α = ⊤ then 1 else α.toReal / (α.toReal - 1)

theorem qExp_top : qExp ⊤ = 1 := by simp [qExp]

theorem qExp_ofReal {a : ℝ} (ha : 1 < a) : qExp (ENNReal.ofReal a) = a / (a - 1) := by
  simp [qExp, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ a)]

/-- An order `1 < α ≤ ∞` is `∞` or a real `a > 1`. -/
theorem one_lt_cases {α : ℝ≥0∞} (hα : 1 < α) :
    α = ⊤ ∨ ∃ a : ℝ, 1 < a ∧ α = ENNReal.ofReal a := by
  rcases order_cases (zero_lt_one.trans hα).ne' with h | h | ⟨a, -, ha1, rfl⟩ | h
  · exact Or.inl h
  · exact absurd h hα.ne'
  · exfalso
    have : ENNReal.ofReal a < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ha1
    exact absurd hα (not_lt.2 this.le)
  · exact Or.inr h

theorem qExp_pos {α : ℝ≥0∞} (hα : 1 < α) : 0 < qExp α := by
  rcases one_lt_cases hα with rfl | ⟨a, ha, rfl⟩
  · rw [qExp_top]; exact one_pos
  · rw [qExp_ofReal ha]; exact div_pos (by linarith) (by linarith)

/-! ## Lemma 9 -/

/-- Every Rényi entropy is at least the min-entropy: `-log max w ≤ H_β(w)`. -/
theorem negLogb_maxAtom_le_renyiEnt {w : Ω → ℝ} (hw : IsLaw w) {β : ℝ≥0∞} (hβ : β ≠ 0) :
    -logb 2 (maxAtom w) ≤ renyiEnt β w := by
  have hM := maxAtom_pos hw
  have hle : ∀ y, w y ≤ maxAtom w := le_maxAtom w
  rcases order_cases hβ with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · rw [renyiEnt_top]
  · rw [renyiEnt_one, shannon]
    have : ∑ y, w y * logb 2 (w y) ≤ ∑ y, w y * logb 2 (maxAtom w) := by
      refine sum_le_sum fun y _ => ?_
      rcases (hw.nonneg y).eq_or_lt with h | h
      · rw [← h]; simp
      · exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two h (hle y)) h.le
    rw [← sum_mul, hw.sum_eq_one, one_mul] at this
    linarith
  · rw [renyiEnt_ofReal ha0 ha1.ne]
    have key : maxAtom w ^ (a - 1) ≤ entSum a w := by
      calc maxAtom w ^ (a - 1) = ∑ y, w y * maxAtom w ^ (a - 1) := by
            rw [← sum_mul, hw.sum_eq_one, one_mul]
        _ ≤ entSum a w := by
          refine sum_le_sum fun y _ => ?_
          rcases (hw.nonneg y).eq_or_lt with h | h
          · rw [← h, zero_mul]; exact rpow_nonneg le_rfl a
          · rw [Predict.rpow_eq_mul_rpow_sub_one h.le ha0.ne']
            exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos h (hle y) (by linarith))
              h.le
    have hlog : (a - 1) * logb 2 (maxAtom w) ≤ logb 2 (entSum a w) := by
      rw [← logb_rpow_eq_mul_logb_of_pos hM]
      exact logb_le_logb_of_le one_lt_two (rpow_pos_of_pos hM _) key
    have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ 1 - a))
    have e : (1 - a)⁻¹ * ((a - 1) * logb 2 (maxAtom w)) = -logb 2 (maxAtom w) := by
      have : 1 - a ≠ 0 := by linarith
      field_simp
      ring
    linarith
  · rw [renyiEnt_ofReal (by linarith) ha1.ne']
    have key : entSum a w ≤ maxAtom w ^ (a - 1) := by
      calc entSum a w ≤ ∑ y, w y * maxAtom w ^ (a - 1) := by
            refine sum_le_sum fun y _ => ?_
            rw [Predict.rpow_eq_mul_rpow_sub_one (hw.nonneg y) (by linarith)]
            exact mul_le_mul_of_nonneg_left (rpow_le_rpow (hw.nonneg y) (hle y) (by linarith))
              (hw.nonneg y)
        _ = maxAtom w ^ (a - 1) := by rw [← sum_mul, hw.sum_eq_one, one_mul]
    have hlog : logb 2 (entSum a w) ≤ (a - 1) * logb 2 (maxAtom w) := by
      rw [← logb_rpow_eq_mul_logb_of_pos hM]
      exact logb_le_logb_of_le one_lt_two (entSum_pos hw a) key
    have := mul_le_mul_of_nonpos_left hlog (inv_nonpos.2 (by linarith : 1 - a ≤ 0))
    have e : (1 - a)⁻¹ * ((a - 1) * logb 2 (maxAtom w)) = -logb 2 (maxAtom w) := by
      have : 1 - a ≠ 0 := by linarith
      field_simp
      ring
    linarith

/-- **Lemma 9**, every order: if `H_β(w) ≤ h`, then `h_* = -log max w ≤ h` and
`τ = 1 - max w ≤ (ln 2) h`. -/
theorem lemma9_maxAtom {w : Ω → ℝ} (hw : IsLaw w) {β : ℝ≥0∞} (hβ : β ≠ 0) {h : ℝ}
    (hh : renyiEnt β w ≤ h) : -logb 2 (maxAtom w) ≤ h ∧ 1 - maxAtom w ≤ Real.log 2 * h := by
  have h1 := (negLogb_maxAtom_le_renyiEnt hw hβ).trans hh
  refine ⟨h1, ?_⟩
  have hM := maxAtom_pos hw
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog := log_le_sub_one_of_pos hM
  have e : Real.log 2 * -logb 2 (maxAtom w) = -Real.log (maxAtom w) := by
    rw [logb]; field_simp
  have := mul_le_mul_of_nonneg_left h1 hl.le
  linarith

/-- **Lemma 9** for `0 < β < 1`, collecting the tail into one atom: if `H_β(w) ≤ h` and
`(ln 2) h ≤ 2^{-1/(1-β)}`, then `τ^β ≤ 4 (1-β) (ln 2) h` with `τ = 1 - max w`. -/
theorem lemma9_tail {w : Ω → ℝ} (hw : IsLaw w) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {h : ℝ}
    (hh : renyiEnt (ENNReal.ofReal β) w ≤ h) (hsmall : Real.log 2 * h ≤ 2 ^ (-(1 - β)⁻¹)) :
    (1 - maxAtom w) ^ β ≤ 4 * (1 - β) * Real.log 2 * h := by
  classical
  have hβ : ENNReal.ofReal β ≠ 0 := by simpa using hβ0
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM := maxAtom_pos hw
  have := Predict.law_nonempty hw
  obtain ⟨s₀, hs₀⟩ := Predict.exists_iSup_eq w
  have hMs : maxAtom w = w s₀ := hs₀
  set τ := 1 - maxAtom w with hτ
  have hτsum : τ = ∑ s ∈ univ.erase s₀, w s := by
    rw [hτ, hMs, ← hw.sum_eq_one, ← add_sum_erase _ _ (mem_univ s₀)]
    ring
  have hτ0 : 0 ≤ τ := hτsum ▸ sum_nonneg fun s _ => hw.nonneg s
  have h0 : 0 ≤ h := by
    have := (negLogb_maxAtom_le_renyiEnt hw hβ).trans hh
    have : logb 2 (maxAtom w) ≤ 0 := by
      rw [hMs]; exact logb_nonpos one_lt_two (hw.nonneg s₀) (Predict.law_le_one hw s₀)
    linarith
  -- collecting the tail into one atom
  have hcollect : maxAtom w + τ ^ β ≤ entSum β w := by
    rw [entSum, ← add_sum_erase _ _ (mem_univ s₀), ← hMs]
    refine add_le_add ?_ ?_
    · have := rpow_le_rpow_of_exponent_ge hM (hMs ▸ Predict.law_le_one hw s₀) hβ1.le
      rwa [rpow_one] at this
    · rcases hτ0.eq_or_lt with ht | ht
      · rw [← ht, zero_rpow hβ0.ne']
        exact sum_nonneg fun s _ => rpow_nonneg (hw.nonneg s) β
      calc τ ^ β = ∑ s ∈ univ.erase s₀, w s * τ ^ (β - 1) := by
            rw [← sum_mul, ← hτsum, Predict.rpow_eq_mul_rpow_sub_one ht.le hβ0.ne']
        _ ≤ ∑ s ∈ univ.erase s₀, w s ^ β := by
          refine sum_le_sum fun s hs => ?_
          rcases (hw.nonneg s).eq_or_lt with h' | h'
          · rw [← h', zero_mul]; exact rpow_nonneg le_rfl β
          rw [Predict.rpow_eq_mul_rpow_sub_one h'.le hβ0.ne']
          have hst : w s ≤ τ := hτsum ▸ single_le_sum (fun t _ => hw.nonneg t) hs
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos h' hst (by linarith)) h'.le
  -- the power sum is controlled by the entropy
  have hent : entSum β w ≤ 2 ^ ((1 - β) * h) := by
    rw [renyiEnt_ofReal hβ0 hβ1.ne] at hh
    have : logb 2 (entSum β w) ≤ (1 - β) * h := by
      have h1β : 0 < 1 - β := by linarith
      have := mul_le_mul_of_nonneg_left hh h1β.le
      rwa [← mul_assoc, mul_inv_cancel₀ h1β.ne', one_mul] at this
    exact (logb_le_iff_le_rpow one_lt_two (entSum_pos hw β)).1 this
  -- `2^x - 1 ≤ 2 x ln 2` for small `x`
  have hsmall1 : (2 : ℝ) ^ (-(1 - β)⁻¹) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (inv_nonneg.2 (by linarith)))
  have hexp : (2 : ℝ) ^ ((1 - β) * h) - 1 ≤ 2 * ((1 - β) * Real.log 2 * h) := by
    rw [rpow_def_of_pos two_pos]
    have hx0 : 0 ≤ Real.log 2 * ((1 - β) * h) :=
      mul_nonneg hl.le (mul_nonneg (by linarith) h0)
    have hx1 : Real.log 2 * ((1 - β) * h) ≤ 1 := by
      have : Real.log 2 * ((1 - β) * h) ≤ Real.log 2 * h := by
        rw [← mul_assoc, mul_comm (Real.log 2) (1 - β), mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg hl.le h0) (by linarith)
      linarith
    have := abs_exp_sub_one_le (x := Real.log 2 * ((1 - β) * h)) (by rwa [abs_of_nonneg hx0])
    rw [abs_of_nonneg hx0] at this
    have e : 2 * (Real.log 2 * ((1 - β) * h)) = 2 * ((1 - β) * Real.log 2 * h) := by ring
    rw [e] at this
    exact (le_abs_self _).trans this
  -- for small `τ`, `τ ≤ τ^β / 2`
  have hτsmall : τ ≤ 2 ^ (-(1 - β)⁻¹) := by
    have := (lemma9_maxAtom hw hβ hh).2
    linarith
  have hhalf : τ ≤ τ ^ β / 2 := by
    rcases hτ0.eq_or_lt with ht | ht
    · rw [← ht, zero_rpow hβ0.ne']; norm_num
    have hpow : τ ^ (1 - β) ≤ 1 / 2 := by
      calc τ ^ (1 - β) ≤ ((2 : ℝ) ^ (-(1 - β)⁻¹)) ^ (1 - β) :=
            rpow_le_rpow hτ0 hτsmall (by linarith)
        _ = 1 / 2 := by
            rw [← rpow_mul (by norm_num), neg_mul, inv_mul_cancel₀ (by linarith), rpow_neg_one]
            norm_num
    calc τ = τ ^ β * τ ^ (1 - β) := by
          rw [← rpow_add ht, show β + (1 - β) = 1 by ring, rpow_one]
      _ ≤ τ ^ β * (1 / 2) := mul_le_mul_of_nonneg_left hpow (rpow_nonneg hτ0 β)
      _ = τ ^ β / 2 := by ring
  have hMτ : maxAtom w = 1 - τ := by rw [hτ]; ring
  rw [hMτ] at hcollect
  nlinarith

/-- **Lemma 9** for `0 < β < 1` in the form of the paper: `τ ≤ c_β h^{1/β}` with
`c_β = (4 (1-β) ln 2)^{1/β}`, when `(ln 2) h ≤ 2^{-1/(1-β)}`. -/
theorem lemma9_tail_root {w : Ω → ℝ} (hw : IsLaw w) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {h : ℝ} (hh : renyiEnt (ENNReal.ofReal β) w ≤ h)
    (hsmall : Real.log 2 * h ≤ 2 ^ (-(1 - β)⁻¹)) :
    1 - maxAtom w ≤ (4 * (1 - β) * Real.log 2) ^ β⁻¹ * h ^ β⁻¹ := by
  have hβ : ENNReal.ofReal β ≠ 0 := by simpa using hβ0
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hτ0 : 0 ≤ 1 - maxAtom w := by
    have := Predict.law_nonempty hw
    obtain ⟨s₀, hs₀⟩ := Predict.exists_iSup_eq w
    rw [maxAtom, hs₀]; linarith [Predict.law_le_one hw s₀]
  have h0 : 0 ≤ h := by
    have := (lemma9_maxAtom hw hβ hh).2
    nlinarith
  have hC : 0 ≤ 4 * (1 - β) * Real.log 2 := by
    have : 0 ≤ 1 - β := by linarith
    positivity
  have key := lemma9_tail hw hβ0 hβ1 hh hsmall
  rw [← mul_rpow hC h0]
  calc 1 - maxAtom w = ((1 - maxAtom w) ^ β) ^ β⁻¹ := (rpow_rpow_inv hτ0 hβ0.ne').symm
    _ ≤ (4 * (1 - β) * Real.log 2 * h) ^ β⁻¹ :=
        rpow_le_rpow (rpow_nonneg hτ0 β) key (inv_nonneg.2 hβ0.le)

/-! ## Paying for a wrong prediction -/

/-- If `ν ≥ w μ` pointwise (`w > 0`), then `H_α(ν) ≤ H_α(μ) + q_α log(1/w)` for
`1 < α ≤ ∞`. -/
theorem renyiEnt_le_of_mul_le {ν μ : Ω → ℝ} (hμ : IsLaw μ) {w : ℝ}
    (hw : 0 < w) (hle : ∀ y, w * μ y ≤ ν y) {α : ℝ≥0∞} (hα : 1 < α) :
    renyiEnt α ν ≤ renyiEnt α μ + qExp α * logb 2 (1 / w) := by
  rw [one_div, logb_inv]
  rcases one_lt_cases hα with rfl | ⟨a, ha, rfl⟩
  · rw [qExp_top, renyiEnt_top, renyiEnt_top, one_mul]
    have := Predict.law_nonempty hμ
    obtain ⟨y₀, hy₀⟩ := Predict.exists_iSup_eq μ
    have hμM := maxAtom_pos hμ
    have hge : w * maxAtom μ ≤ maxAtom ν := by
      rw [maxAtom, hy₀]; exact (hle y₀).trans (le_maxAtom ν y₀)
    have := logb_le_logb_of_le one_lt_two (mul_pos hw hμM) hge
    rw [logb_mul hw.ne' hμM.ne'] at this
    linarith
  · rw [qExp_ofReal ha, renyiEnt_ofReal (by linarith) ha.ne', renyiEnt_ofReal (by linarith) ha.ne']
    have hpow : w ^ a * entSum a μ ≤ entSum a ν := by
      rw [entSum, entSum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_rpow hw.le (hμ.nonneg y)]
      exact rpow_le_rpow (mul_nonneg hw.le (hμ.nonneg y)) (hle y) (by linarith)
    have hS := entSum_pos hμ a
    have hlog : a * logb 2 w + logb 2 (entSum a μ) ≤ logb 2 (entSum a ν) := by
      rw [← logb_rpow_eq_mul_logb_of_pos hw, ← logb_mul (rpow_pos_of_pos hw a).ne' hS.ne']
      exact logb_le_logb_of_le one_lt_two (mul_pos (rpow_pos_of_pos hw a) hS) hpow
    have := mul_le_mul_of_nonpos_left hlog (inv_nonpos.2 (by linarith : 1 - a ≤ 0))
    have e : (1 - a)⁻¹ * (a * logb 2 w + logb 2 (entSum a μ)) =
        (1 - a)⁻¹ * logb 2 (entSum a μ) + a / (a - 1) * -logb 2 w := by
      have : a - 1 ≠ 0 := by linarith
      have : 1 - a ≠ 0 := by linarith
      field_simp
      ring
    linarith

/-- **Paying for a wrong prediction.** For `ν = (1-w) U + w μ` with `0 < w ≤ 1` and
`1 < α ≤ ∞`: `H_α(ν) ≤ H_α(μ) + q_α log(1/w)`. -/
theorem renyiEnt_mixUnif_le {μ : Ω → ℝ} (hμ : IsLaw μ) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    {α : ℝ≥0∞} (hα : 1 < α) :
    renyiEnt α (fun y => (1 - w) * unifLaw Ω y + w * μ y) ≤
      renyiEnt α μ + qExp α * logb 2 (1 / w) := by
  have hU : ∀ y, 0 ≤ unifLaw Ω y := fun _ => inv_nonneg.2 (Nat.cast_nonneg _)
  refine renyiEnt_le_of_mul_le hμ hw0 (fun y => ?_) hα
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - w) (hU y)
  linarith

/-! ## One predictor for both parts -/

/-- Raising the reference law by a factor costs at most its logarithm: if `ν' ≥ c ν` then
`D_α(μ ‖ ν') ≤ D_α(μ ‖ ν) + log(1/c)` for `1 < α ≤ ∞`. -/
theorem renyiDivReal_le_of_ref_ge {μ ν ν' : Ω → ℝ} (hμ : IsLaw μ) (hν : ∀ y, 0 ≤ ν y)
    (hsupp : ∀ y, 0 < μ y → 0 < ν y) {c : ℝ} (hc : 0 < c) (hge : ∀ y, c * ν y ≤ ν' y)
    {α : ℝ≥0∞} (hα : 1 < α) :
    renyiDivReal α μ ν' ≤ renyiDivReal α μ ν + logb 2 (1 / c) := by
  have hsupp' : ∀ y, 0 < μ y → 0 < ν' y := fun y hy =>
    (mul_pos hc (hsupp y hy)).trans_le (hge y)
  have hν' : ∀ y, 0 ≤ ν' y := fun y => (mul_nonneg hc.le (hν y)).trans (hge y)
  rw [one_div, logb_inv]
  rcases one_lt_cases hα with rfl | ⟨a, ha, rfl⟩
  · rw [renyiDivReal_top, renyiDivReal_top]
    have := Predict.law_nonempty hμ
    obtain ⟨y₀, hy₀⟩ := Predict.law_exists_pos hμ
    have hpos : 0 < ⨆ y, μ y / ν y :=
      (div_pos hy₀ (hsupp y₀ hy₀)).trans_le (Predict.le_iSup_fin (fun y => μ y / ν y) y₀)
    have hpos' : 0 < ⨆ y, μ y / ν' y :=
      (div_pos hy₀ (hsupp' y₀ hy₀)).trans_le (Predict.le_iSup_fin (fun y => μ y / ν' y) y₀)
    have hle : ⨆ y, μ y / ν' y ≤ (⨆ y, μ y / ν y) / c := by
      refine ciSup_le fun y => ?_
      rcases (hμ.nonneg y).eq_or_lt with h | h
      · rw [← h, zero_div]; exact div_nonneg hpos.le hc.le
      rw [le_div_iff₀ hc]
      calc μ y / ν' y * c ≤ μ y / (c * ν y) * c := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h.le
              (mul_pos hc (hsupp y h)) (hge y)) hc.le
        _ = μ y / ν y := by field_simp
        _ ≤ ⨆ y, μ y / ν y := Predict.le_iSup_fin (fun y => μ y / ν y) y
    have := logb_le_logb_of_le one_lt_two hpos' hle
    rw [logb_div hpos.ne' hc.ne'] at this
    linarith
  · rw [renyiDivReal_ofReal (by linarith) ha.ne', renyiDivReal_ofReal (by linarith) ha.ne']
    have hpow : powSum a μ ν' ≤ c ^ (1 - a) * powSum a μ ν := by
      rw [powSum, powSum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rcases (hμ.nonneg y).eq_or_lt with h | h
      · rw [← h, zero_rpow (by linarith), zero_mul, zero_mul, mul_zero]
      rw [mul_left_comm, ← mul_rpow hc.le (hν y)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (mul_pos hc (hsupp y h)) (hge y)
        (by linarith)) (rpow_nonneg (hμ.nonneg y) a)
    have hS := powSum_pos hμ hν hsupp a
    have hS' := powSum_pos hμ hν' hsupp' a
    have hlog : logb 2 (powSum a μ ν') ≤ (1 - a) * logb 2 c + logb 2 (powSum a μ ν) := by
      rw [← logb_rpow_eq_mul_logb_of_pos hc, ← logb_mul (rpow_pos_of_pos hc _).ne' hS.ne']
      exact logb_le_logb_of_le one_lt_two hS' hpow
    have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ a - 1))
    have e : (a - 1)⁻¹ * ((1 - a) * logb 2 c + logb 2 (powSum a μ ν)) =
        (a - 1)⁻¹ * logb 2 (powSum a μ ν) + -logb 2 c := by
      have : a - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith

/-- Bounding a sum by twice its larger term, in logarithms: if `N ≤ (1-τ) N₁ + τ N₂` then
`q log N ≤ q + max (q log N₁) (q log τ + q log N₂)`. -/
theorem mul_logb_le_of_le_mix {q N N₁ N₂ τ : ℝ} (hq : 0 < q) (hN : 0 < N) (h₁ : 0 < N₁)
    (h₂ : 0 < N₂) (hτ0 : 0 < τ) (hle : N ≤ (1 - τ) * N₁ + τ * N₂) :
    q * logb 2 N ≤ q + max (q * logb 2 N₁) (q * logb 2 τ + q * logb 2 N₂) := by
  rcases le_or_gt ((1 - τ) * N₁) (τ * N₂) with h | h
  · have hb : N ≤ 2 * (τ * N₂) := by linarith
    have := logb_le_logb_of_le one_lt_two hN hb
    rw [logb_mul two_ne_zero (mul_pos hτ0 h₂).ne', logb_mul hτ0.ne' h₂.ne',
      logb_self_eq_one one_lt_two] at this
    have := mul_le_mul_of_nonneg_left this hq.le
    refine this.trans ?_
    rw [mul_add, mul_add, mul_one, add_le_add_iff_left]
    exact le_max_right _ _
  · have hb : N ≤ 2 * N₁ := by nlinarith
    have := logb_le_logb_of_le one_lt_two hN hb
    rw [logb_mul two_ne_zero h₁.ne', logb_self_eq_one one_lt_two] at this
    have := mul_le_mul_of_nonneg_left this hq.le
    refine this.trans ?_
    rw [mul_add, mul_one, add_le_add_iff_left]
    exact le_max_left _ _

/-- The triangle inequality in `L^a(R)` for `a > 1`, written with power sums:
`S((1-τ) P₁ + τ P₂)^{1/a} ≤ (1-τ) S(P₁)^{1/a} + τ S(P₂)^{1/a}`, `S(f) = ∑ f^a R^{1-a}`. -/
theorem powSum_mix_rpow_le {P₁ P₂ R : Ω → ℝ} (h₁ : ∀ y, 0 ≤ P₁ y) (h₂ : ∀ y, 0 ≤ P₂ y)
    (hR : ∀ y, 0 < R y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {a : ℝ} (ha : 1 < a) :
    powSum a (fun y => s * P₁ y + t * P₂ y) R ^ (1 / a) ≤
      s * powSum a P₁ R ^ (1 / a) + t * powSum a P₂ R ^ (1 / a) := by
  set g : Ω → ℝ := fun y => R y ^ ((1 - a) / a) with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => rpow_nonneg (hR y).le _
  have hpow : ∀ f : Ω → ℝ, (∀ y, 0 ≤ f y) → powSum a f R = ∑ y, (f y * g y) ^ a := by
    intro f hf
    refine sum_congr rfl fun y _ => ?_
    rw [mul_rpow (hf y) (hg0 y), hg, ← rpow_mul (hR y).le, div_mul_cancel₀ _ (by linarith)]
  have hscale : ∀ (c : ℝ) (f : Ω → ℝ), 0 ≤ c → (∀ y, 0 ≤ f y) →
      (∑ y, (c * f y * g y) ^ a) ^ (1 / a) = c * powSum a f R ^ (1 / a) := by
    intro c f hc hf
    rw [hpow f hf]
    simp only [mul_assoc, mul_rpow hc (mul_nonneg (hf _) (hg0 _))]
    rw [← mul_sum, mul_rpow (rpow_nonneg hc a) (sum_nonneg fun y _ =>
      rpow_nonneg (mul_nonneg (hf y) (hg0 y)) a), one_div, rpow_rpow_inv hc (by linarith)]
  have hmix : ∀ y, 0 ≤ s * P₁ y + t * P₂ y := fun y =>
    add_nonneg (mul_nonneg hs (h₁ y)) (mul_nonneg ht (h₂ y))
  rw [hpow _ hmix, ← hscale s P₁ hs h₁, ← hscale t P₂ ht h₂]
  have := Real.Lp_add_le_of_nonneg (s := univ) (f := fun y => s * P₁ y * g y)
    (g := fun y => t * P₂ y * g y) ha.le
    (fun y _ => mul_nonneg (mul_nonneg hs (h₁ y)) (hg0 y))
    (fun y _ => mul_nonneg (mul_nonneg ht (h₂ y)) (hg0 y))
  convert this using 3 with y
  rw [add_mul]

/-- `D_a(f ‖ R) = q_a log S(f)^{1/a}` for `a > 1`. -/
theorem renyiDivReal_eq_qExp_mul {f R : Ω → ℝ} {a : ℝ} (ha : 1 < a) (hS : 0 < powSum a f R) :
    renyiDivReal (ENNReal.ofReal a) f R = a / (a - 1) * logb 2 (powSum a f R ^ (1 / a)) := by
  rw [renyiDivReal_ofReal (by linarith) ha.ne', logb_rpow_eq_mul_logb_of_pos hS]
  have : a - 1 ≠ 0 := by linarith
  have : a ≠ 0 := by linarith
  field_simp

/-- **The `L^α` triangle step of "One predictor for both parts".** For laws `P₁, P₂, Q, U` with
`U > 0`, `P = (1-τ) P₁ + τ P₂` with `0 < τ ≤ 1`, the predictor `Q̃ = (Q + U)/2` and
`1 < α ≤ ∞`:
`D_α(P ‖ Q̃) ≤ 1 + q_α + max (D_α(P₁ ‖ Q), D_α(P₂ ‖ U) + q_α log τ)`.
The support condition on `P₁` loses nothing: otherwise `D_α(P₁ ‖ Q) = ∞`. -/
theorem renyiDivReal_mix_le_triangle {P₁ P₂ Q U : Ω → ℝ} (h₁ : IsLaw P₁) (h₂ : IsLaw P₂)
    (hQ : IsLaw Q) (hU : IsLaw U) (hUpos : ∀ y, 0 < U y) (hsupp : ∀ y, 0 < P₁ y → 0 < Q y)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {α : ℝ≥0∞} (hα : 1 < α) :
    renyiDivReal α (fun y => (1 - τ) * P₁ y + τ * P₂ y) (fun y => (Q y + U y) / 2) ≤
      1 + qExp α + max (renyiDivReal α P₁ Q) (renyiDivReal α P₂ U + qExp α * logb 2 τ) := by
  set R : Ω → ℝ := fun y => (Q y + U y) / 2 with hRdef
  set P : Ω → ℝ := fun y => (1 - τ) * P₁ y + τ * P₂ y with hPdef
  have hR : ∀ y, 0 < R y := fun y => by
    simp only [hRdef]; linarith [hQ.nonneg y, hUpos y]
  have hP : IsLaw P :=
    ⟨fun y => add_nonneg (mul_nonneg (by linarith) (h₁.nonneg y)) (mul_nonneg hτ0.le
      (h₂.nonneg y)), by
      simp only [hPdef, sum_add_distrib, ← mul_sum, h₁.sum_eq_one, h₂.sum_eq_one]; ring⟩
  have hhalfQ : ∀ y, 1 / 2 * Q y ≤ R y := fun y => by
    simp only [hRdef]; linarith [hUpos y]
  have hhalfU : ∀ y, 1 / 2 * U y ≤ R y := fun y => by
    simp only [hRdef]; linarith [hQ.nonneg y]
  have hlog2 : logb 2 (1 / (1 / 2 : ℝ)) = 1 := by norm_num
  have hd₁ := renyiDivReal_le_of_ref_ge h₁ hQ.nonneg hsupp (by norm_num) hhalfQ hα
  have hd₂ := renyiDivReal_le_of_ref_ge h₂ hU.nonneg (fun y _ => hUpos y) (by norm_num)
    hhalfU hα
  rw [hlog2] at hd₁ hd₂
  have hpos : ∀ f : Ω → ℝ, IsLaw f → ∀ y, 0 < f y → 0 < R y := fun _ _ y _ => hR y
  suffices key : renyiDivReal α P R ≤
      qExp α + max (renyiDivReal α P₁ R) (qExp α * logb 2 τ + renyiDivReal α P₂ R) by
    have hm : max (renyiDivReal α P₁ R) (qExp α * logb 2 τ + renyiDivReal α P₂ R) ≤
        1 + max (renyiDivReal α P₁ Q) (renyiDivReal α P₂ U + qExp α * logb 2 τ) := by
      apply max_le
      · linarith [le_max_left (renyiDivReal α P₁ Q) (renyiDivReal α P₂ U + qExp α * logb 2 τ)]
      · linarith [le_max_right (renyiDivReal α P₁ Q) (renyiDivReal α P₂ U + qExp α * logb 2 τ)]
    linarith
  rcases one_lt_cases hα with rfl | ⟨a, ha, rfl⟩
  · rw [qExp_top, one_mul, renyiDivReal_top, renyiDivReal_top, renyiDivReal_top]
    have hsupP : ∀ f : Ω → ℝ, IsLaw f → 0 < ⨆ y, f y / R y := fun f hf => by
      have := Predict.law_nonempty hf
      obtain ⟨y₀, hy₀⟩ := Predict.law_exists_pos hf
      exact (div_pos hy₀ (hR y₀)).trans_le (Predict.le_iSup_fin (fun y => f y / R y) y₀)
    have hle : ⨆ y, P y / R y ≤ (1 - τ) * (⨆ y, P₁ y / R y) + τ * ⨆ y, P₂ y / R y := by
      have := Predict.law_nonempty hP
      refine ciSup_le fun y => ?_
      have e : P y / R y = (1 - τ) * (P₁ y / R y) + τ * (P₂ y / R y) := by
        simp only [hPdef]; field_simp
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left (Predict.le_iSup_fin (fun y => P₁ y / R y) y)
        (by linarith)) (mul_le_mul_of_nonneg_left (Predict.le_iSup_fin (fun y => P₂ y / R y) y)
        hτ0.le)
    have := mul_logb_le_of_le_mix one_pos (hsupP P hP) (hsupP P₁ h₁) (hsupP P₂ h₂) hτ0 hle
    simpa only [one_mul] using this
  · rw [qExp_ofReal ha]
    have hS : ∀ f : Ω → ℝ, IsLaw f → 0 < powSum a f R := fun f hf =>
      powSum_pos hf (fun y => (hR y).le) (fun y _ => hR y) a
    have hN : ∀ f : Ω → ℝ, IsLaw f → 0 < powSum a f R ^ (1 / a) := fun f hf =>
      rpow_pos_of_pos (hS f hf) _
    rw [renyiDivReal_eq_qExp_mul ha (hS P hP), renyiDivReal_eq_qExp_mul ha (hS P₁ h₁),
      renyiDivReal_eq_qExp_mul ha (hS P₂ h₂)]
    exact mul_logb_le_of_le_mix (div_pos (by linarith) (by linarith)) (hN P hP) (hN P₁ h₁)
      (hN P₂ h₂) hτ0 (powSum_mix_rpow_le h₁.nonneg h₂.nonneg hR (by linarith) hτ0.le ha)

end Irrev.Share.Mix
