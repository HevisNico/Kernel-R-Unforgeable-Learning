import IrrevCapRenyi

/-! # The Rényi radius of a family of translates

`capacity.tex`, section "Prediction and the order of the limits", paragraph "A translation
argument for every order":

> On a binary cube of size `N` the minimax Rényi divergence for the translates of `μ` is
> `log N - H_α(μ)`. Uniform prediction attains it.

We prove this for every order `0 < α ≤ ∞` and every finite space `Ω`, with translations replaced
by any *regular family* of relabellings `σ i : Ω → Ω` (`RegularFamily`): each `σ i` is a
bijection, and for every `y` the map `i ↦ σ i y` is a bijection. Translations of a finite
additive group (`regularFamily_sub`) and bitwise `xor` masks on `V → Bool`
(`regularFamily_xor`) are regular. The translates of `μ` are the laws `μ ∘ σ i`.

## Main results
* `exists_translate_ge`: for every law `Q` some translate has
  `D_α(μ ∘ σ i ‖ Q) ≥ log |Ω| - H_α(μ)` (the averaging argument; for `α ≥ 1` a `Q` with a zero
  is caught by a translate putting mass there, giving `D_α = ∞`).
* `renyiDiv_translate_unifLaw`: uniform prediction has exactly this cost for every translate.
* `minimax_translates`: `inf_Q sup_i D_α(μ ∘ σ i ‖ Q) = log |Ω| - H_α(μ)`.
-/

noncomputable section

namespace Irrev.Cap

open Finset Real Predict
open scoped ENNReal

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- A regular family of relabellings: every `σ i` is a bijection, and every point `y` is sent by
exactly one member to each point (`i ↦ σ i y` is a bijection). -/
structure RegularFamily (σ : ι → Ω → Ω) : Prop where
  bij : ∀ i, Function.Bijective (σ i)
  orbit : ∀ y, Function.Bijective fun i => σ i y

/-- Translations `y ↦ y - t` of a finite additive group. -/
theorem regularFamily_sub (G : Type*) [AddGroup G] [Fintype G] :
    RegularFamily (fun t y : G => y - t) where
  bij t := (Equiv.subRight t).bijective
  orbit y := (Equiv.subLeft y).bijective

/-- Bitwise `xor` masks on Boolean configurations. -/
theorem regularFamily_xor (V : Type*) [Fintype V] [DecidableEq V] :
    RegularFamily (fun (z y : V → Bool) v => xor (y v) (z v)) where
  bij z := Function.Involutive.bijective fun y => by
    funext v; beta_reduce; cases y v <;> cases z v <;> rfl
  orbit y := Function.Involutive.bijective fun z => by
    funext v; beta_reduce; cases y v <;> cases z v <;> rfl

namespace RegularFamily

variable {σ : ι → Ω → Ω} (h : RegularFamily σ)
include h

theorem sum_comp (g : Ω → ℝ) (y : Ω) : ∑ i, g (σ i y) = ∑ s, g s :=
  (h.orbit y).sum_comp g

theorem card_eq [Nonempty Ω] : Fintype.card ι = Fintype.card Ω :=
  Fintype.card_of_bijective (h.orbit (Classical.arbitrary Ω))

omit [Fintype ι] in
theorem isLaw_comp {μ : Ω → ℝ} (hμ : IsLaw μ) (i : ι) : IsLaw (μ ∘ σ i) where
  nonneg y := hμ.nonneg _
  sum_eq_one := by rw [← hμ.sum_eq_one]; exact (h.bij i).sum_comp μ

omit [Fintype ι] in
theorem renyiEnt_comp (μ : Ω → ℝ) (α : ℝ≥0∞) (i : ι) :
    renyiEnt α (μ ∘ σ i) = renyiEnt α μ :=
  renyiEnt_comp_equiv (Equiv.ofBijective _ (h.bij i)) μ α

/-- Averaging the power sum over the translates (paper: the result is
`N⁻¹ (∑ μ^α)(∑ Q^(1-α))`; here summed rather than averaged). -/
theorem sum_powSum (μ Q : Ω → ℝ) (a : ℝ) :
    ∑ i, powSum a (μ ∘ σ i) Q = entSum a μ * ∑ y, Q y ^ (1 - a) := by
  simp only [powSum, Function.comp]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, h.sum_comp (fun s => μ s ^ a) y, entSum]

omit [Fintype ι] in
/-- If `Q` vanishes somewhere, some translate of a law puts mass there. -/
theorem exists_suppFails {μ Q : Ω → ℝ} (hμ : IsLaw μ) {y₀ : Ω} (hy₀ : Q y₀ ≤ 0) :
    ∃ i, SuppFails (μ ∘ σ i) Q := by
  obtain ⟨s₀, hs₀⟩ := law_exists_pos hμ
  obtain ⟨i, hi⟩ := (h.orbit y₀).2 s₀
  exact ⟨i, y₀, by simp only [Function.comp, hi]; exact hs₀, hy₀⟩

end RegularFamily

/-- `N^a ≤ ∑ Q^(1-a)` for `a > 1` and a positive law `Q` on `N` points. -/
theorem Predict.card_rpow_le_sum {a : ℝ} (ha : 1 < a) {Q : Ω → ℝ} (hQ : IsLaw Q)
    (hQpos : ∀ y, 0 < Q y) : (Fintype.card Ω : ℝ) ^ a ≤ ∑ y, Q y ^ (1 - a) := by
  have := law_nonempty hQ
  have hN := card_pos_real (Ω := Ω)
  have h1 := one_le_powSum ha unifLaw_isLaw hQ fun y _ => hQpos y
  have e : powSum a (unifLaw Ω) Q = ((Fintype.card Ω : ℝ) ^ a)⁻¹ * ∑ y, Q y ^ (1 - a) := by
    rw [powSum, mul_sum]
    simp only [unifLaw, inv_rpow hN.le]
  rw [e] at h1
  have hpos : 0 < (Fintype.card Ω : ℝ) ^ a := rpow_pos_of_pos hN a
  rwa [le_inv_mul_iff₀ hpos, mul_one] at h1

/-- `∑ Q^(1-a) ≤ N^a` for `0 < a < 1` and a law `Q` on `N` points. -/
theorem Predict.sum_le_card_rpow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {Q : Ω → ℝ}
    (hQ : IsLaw Q) : ∑ y, Q y ^ (1 - a) ≤ (Fintype.card Ω : ℝ) ^ a := by
  have := law_nonempty hQ
  have hN := card_pos_real (Ω := Ω)
  have h1 := powSum_le_one ha0 ha1 unifLaw_isLaw hQ
  have e : powSum a (unifLaw Ω) Q = ((Fintype.card Ω : ℝ) ^ a)⁻¹ * ∑ y, Q y ^ (1 - a) := by
    rw [powSum, mul_sum]
    simp only [unifLaw, inv_rpow hN.le]
  rw [e] at h1
  have hpos : 0 < (Fintype.card Ω : ℝ) ^ a := rpow_pos_of_pos hN a
  rwa [inv_mul_le_iff₀ hpos, mul_one] at h1

/-- `∑ log Q ≤ -N log N` (Gibbs' inequality against the uniform law). -/
theorem Predict.sum_logb_le {Q : Ω → ℝ} (hQ : IsLaw Q) (hQpos : ∀ y, 0 < Q y) :
    ∑ y, logb 2 (Q y) ≤ -(Fintype.card Ω * logb 2 (Fintype.card Ω)) := by
  have := law_nonempty hQ
  have hN := card_pos_real (Ω := Ω)
  have h := kl_nonneg (unifLaw_isLaw (Ω := Ω)) hQ fun y _ => hQpos y
  have e : ∀ y, unifLaw Ω y * logb 2 (unifLaw Ω y / Q y) =
      (Fintype.card Ω : ℝ)⁻¹ * (-logb 2 (Fintype.card Ω) - logb 2 (Q y)) := by
    intro y
    simp only [unifLaw]
    rw [logb_div (inv_pos.2 hN).ne' (hQpos y).ne', logb_inv]
  simp only [e, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  have := (mul_nonneg_iff_of_pos_left (inv_pos.2 hN)).1 h
  linarith

section Orders

variable {σ : ι → Ω → Ω} (h : RegularFamily σ) {μ : Ω → ℝ} (hμ : IsLaw μ) {Q : Ω → ℝ}
  (hQ : IsLaw Q)
include h hμ hQ

/-- Order `0 < a < 1`: average the power sum over the translates; `Q` may vanish. -/
theorem exists_translate_ge_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ i, ENNReal.ofReal (logb 2 (Fintype.card Ω) - renyiEnt (ENNReal.ofReal a) μ) ≤
      renyiDiv (ENNReal.ofReal a) (μ ∘ σ i) Q := by
  have := law_nonempty hμ
  have hN := card_pos_real (Ω := Ω)
  have hcard := h.card_eq
  have hιne : (univ : Finset ι).Nonempty := by
    rw [univ_nonempty_iff, ← Fintype.card_pos_iff, hcard]; exact Fintype.card_pos
  have hsum := h.sum_powSum μ Q a
  have hle : ∑ i, powSum a (μ ∘ σ i) Q ≤
      ∑ _i : ι, entSum a μ * (Fintype.card Ω : ℝ) ^ (a - 1) := by
    rw [hsum, sum_const, card_univ, hcard, nsmul_eq_mul]
    have := Predict.sum_le_card_rpow ha0 ha1 hQ
    have e : (Fintype.card Ω : ℝ) * (entSum a μ * (Fintype.card Ω : ℝ) ^ (a - 1)) =
        entSum a μ * (Fintype.card Ω : ℝ) ^ a := by
      rw [rpow_sub hN, rpow_one]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left this (entSum_pos hμ a).le
  obtain ⟨j, -, hj⟩ := exists_le_of_sum_le hιne hle
  refine ⟨j, ?_⟩
  rw [renyiDiv_of_lt_one ha0 ha1]
  split_ifs with h0
  · exact le_top
  push Not at h0
  rw [renyiDivReal_ofReal ha0 ha1.ne, renyiEnt_ofReal ha0 ha1.ne]
  apply ENNReal.ofReal_le_ofReal
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) h0 hj
  rw [logb_mul (entSum_pos hμ a).ne' (rpow_pos_of_pos hN _).ne',
    logb_rpow_eq_mul_logb_of_pos hN] at hlog
  have hinv : (a - 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
  have := mul_le_mul_of_nonpos_left hlog hinv.le
  have e1 : (a - 1)⁻¹ * (logb 2 (entSum a μ) + (a - 1) * logb 2 (Fintype.card Ω)) =
      logb 2 (Fintype.card Ω) - (1 - a)⁻¹ * logb 2 (entSum a μ) := by
    have : a - 1 ≠ 0 := by linarith
    have : 1 - a ≠ 0 := by linarith
    field_simp; ring
  linarith

variable (hz : ∀ y, 0 < Q y)
include hz

/-- Order `a > 1` and a positive `Q`: average the power sum over the translates. -/
theorem exists_translate_ge_of_one_lt {a : ℝ} (ha1 : 1 < a) :
    ∃ i, logb 2 (Fintype.card Ω) - renyiEnt (ENNReal.ofReal a) μ ≤
      renyiDivReal (ENNReal.ofReal a) (μ ∘ σ i) Q := by
  have := law_nonempty hμ
  have hN := card_pos_real (Ω := Ω)
  have hcard := h.card_eq
  have hιne : (univ : Finset ι).Nonempty := by
    rw [univ_nonempty_iff, ← Fintype.card_pos_iff, hcard]; exact Fintype.card_pos
  have hsum := h.sum_powSum μ Q a
  have hle : ∑ _i : ι, entSum a μ * (Fintype.card Ω : ℝ) ^ (a - 1) ≤
      ∑ i, powSum a (μ ∘ σ i) Q := by
    rw [hsum, sum_const, card_univ, hcard, nsmul_eq_mul]
    have := Predict.card_rpow_le_sum ha1 hQ hz
    have e : (Fintype.card Ω : ℝ) * (entSum a μ * (Fintype.card Ω : ℝ) ^ (a - 1)) =
        entSum a μ * (Fintype.card Ω : ℝ) ^ a := by
      rw [rpow_sub hN, rpow_one]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left this (entSum_pos hμ a).le
  obtain ⟨j, -, hj⟩ := exists_le_of_sum_le hιne hle
  refine ⟨j, ?_⟩
  have ha0 : 0 < a := by linarith
  rw [renyiDivReal_ofReal ha0 ha1.ne', renyiEnt_ofReal ha0 ha1.ne']
  have hc : 0 < entSum a μ * (Fintype.card Ω : ℝ) ^ (a - 1) :=
    mul_pos (entSum_pos hμ a) (rpow_pos_of_pos hN _)
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) hc hj
  rw [logb_mul (entSum_pos hμ a).ne' (rpow_pos_of_pos hN _).ne',
    logb_rpow_eq_mul_logb_of_pos hN] at hlog
  have hinv : 0 < (a - 1)⁻¹ := inv_pos.2 (by linarith)
  have := mul_le_mul_of_nonneg_left hlog hinv.le
  have e1 : (a - 1)⁻¹ * (logb 2 (entSum a μ) + (a - 1) * logb 2 (Fintype.card Ω)) =
      logb 2 (Fintype.card Ω) - (1 - a)⁻¹ * logb 2 (entSum a μ) := by
    have : a - 1 ≠ 0 := by linarith
    have : 1 - a ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- Order one and a positive `Q`: the average divergence is the uniform cost plus
`D(uniform ‖ Q)`. -/
theorem exists_translate_ge_one :
    ∃ i, logb 2 (Fintype.card Ω) - renyiEnt 1 μ ≤ renyiDivReal 1 (μ ∘ σ i) Q := by
  have := law_nonempty hμ
  have hcard := h.card_eq
  have hιne : (univ : Finset ι).Nonempty := by
    rw [univ_nonempty_iff, ← Fintype.card_pos_iff, hcard]; exact Fintype.card_pos
  have hterm : ∀ i y, (μ ∘ σ i) y * logb 2 ((μ ∘ σ i) y / Q y) =
      (μ ∘ σ i) y * logb 2 ((μ ∘ σ i) y) - (μ ∘ σ i) y * logb 2 (Q y) := by
    intro i y
    rcases (hμ.nonneg (σ i y)).eq_or_lt with h0 | h0
    · simp only [Function.comp, ← h0]; simp
    · simp only [Function.comp]
      rw [logb_div h0.ne' (hz y).ne']; ring
  have hsum : ∑ i, renyiDivReal 1 (μ ∘ σ i) Q =
      Fintype.card Ω * renyiEnt 1 μ * (-1) - ∑ y, logb 2 (Q y) := by
    simp only [renyiDivReal_one, hterm, sum_sub_distrib]
    have e1 : ∀ i, ∑ y, (μ ∘ σ i) y * logb 2 ((μ ∘ σ i) y) = -renyiEnt 1 μ := by
      intro i
      rw [← h.renyiEnt_comp μ 1 i, renyiEnt_one, shannon, neg_neg]
    have e2 : ∑ i, ∑ y, (μ ∘ σ i) y * logb 2 (Q y) = ∑ y, logb 2 (Q y) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simp only [Function.comp, ← sum_mul]
      rw [h.sum_comp μ y, hμ.sum_eq_one, one_mul]
    rw [e2]
    simp only [e1, sum_const, card_univ, hcard, nsmul_eq_mul]
    ring
  have hgibbs := Predict.sum_logb_le hQ hz
  have hle : ∑ _i : ι, (logb 2 (Fintype.card Ω) - renyiEnt 1 μ) ≤
      ∑ i, renyiDivReal 1 (μ ∘ σ i) Q := by
    rw [hsum, sum_const, card_univ, hcard, nsmul_eq_mul]
    nlinarith
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le hιne hle
  exact ⟨i, hi⟩

omit [Fintype ι] in
/-- Order `∞` and a positive `Q`: align a largest atom of `μ` with a smallest atom of `Q`. -/
theorem exists_translate_ge_top :
    ∃ i, logb 2 (Fintype.card Ω) - renyiEnt ⊤ μ ≤ renyiDivReal ⊤ (μ ∘ σ i) Q := by
  have := law_nonempty hμ
  have hN := card_pos_real (Ω := Ω)
  obtain ⟨s₀, hs₀⟩ := exists_iSup_eq μ
  obtain ⟨y₀, -, hy₀⟩ := exists_min_image univ Q univ_nonempty
  obtain ⟨i, hi⟩ := (h.orbit y₀).2 s₀
  refine ⟨i, ?_⟩
  have hQy₀ : Q y₀ * Fintype.card Ω ≤ 1 := by
    rw [← hQ.sum_eq_one, mul_comm, ← nsmul_eq_mul, ← card_univ]
    exact card_nsmul_le_sum _ _ _ fun y _ => hy₀ y (mem_univ y)
  have hμs₀ : 0 < μ s₀ := hs₀ ▸ maxAtom_pos hμ
  rw [renyiEnt_top, renyiDivReal_top, maxAtom, hs₀, sub_neg_eq_add,
    ← logb_mul hN.ne' hμs₀.ne']
  have hval : (μ ∘ σ i) y₀ / Q y₀ = μ s₀ / Q y₀ := by simp only [Function.comp, hi]
  refine (logb_le_logb_of_le (by norm_num) (mul_pos hN hμs₀) ?_).trans
    (logb_le_logb_of_le (by norm_num) (div_pos hμs₀ (hz y₀))
      (hval ▸ le_iSup_fin (fun y => (μ ∘ σ i) y / Q y) y₀))
  rw [le_div_iff₀ (hz y₀)]
  calc (Fintype.card Ω : ℝ) * μ s₀ * Q y₀ = μ s₀ * (Q y₀ * Fintype.card Ω) := by ring
    _ ≤ μ s₀ * 1 := mul_le_mul_of_nonneg_left hQy₀ hμs₀.le
    _ = μ s₀ := mul_one _

end Orders

/-- **The translation lower bound** (every order `0 < α ≤ ∞`): whatever law `Q` is predicted,
some translate of `μ` is at Rényi divergence at least `log |Ω| - H_α(μ)` from it. For `α ≥ 1`
a `Q` with a zero is caught by a translate putting mass there (`D_α = ∞`). -/
theorem exists_translate_ge {σ : ι → Ω → Ω} (h : RegularFamily σ) {μ : Ω → ℝ} (hμ : IsLaw μ)
    {Q : Ω → ℝ} (hQ : IsLaw Q) {α : ℝ≥0∞} (hα : α ≠ 0) :
    ∃ i, ENNReal.ofReal (logb 2 (Fintype.card Ω) - renyiEnt α μ) ≤ renyiDiv α (μ ∘ σ i) Q := by
  classical
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  rotate_left 2
  · exact exists_translate_ge_of_lt_one h hμ hQ ha0 ha1
  all_goals
    by_cases hz : ∃ y₀, Q y₀ ≤ 0
    · obtain ⟨y₀, hy₀⟩ := hz
      obtain ⟨i, hi⟩ := h.exists_suppFails hμ hy₀
      refine ⟨i, ?_⟩
      first
        | rw [renyiDiv_top]
        | rw [renyiDiv_one]
        | rw [renyiDiv_of_one_lt (by assumption)]
      simp [hi]
    push Not at hz
    have hsupp : ∀ i y, 0 < (μ ∘ σ i) y → 0 < Q y := fun _ y _ => hz y
    simp only [fun i => renyiDiv_eq_ofReal (h.isLaw_comp hμ i) hQ.nonneg (hsupp i)]
  · obtain ⟨i, hi⟩ := exists_translate_ge_of_one_lt h hμ hQ hz ha1
    exact ⟨i, ENNReal.ofReal_le_ofReal hi⟩
  · obtain ⟨i, hi⟩ := exists_translate_ge_top h hμ hQ hz
    exact ⟨i, ENNReal.ofReal_le_ofReal hi⟩
  · obtain ⟨i, hi⟩ := exists_translate_ge_one h hμ hQ hz
    exact ⟨i, ENNReal.ofReal_le_ofReal hi⟩

omit [Fintype ι] in
/-- Uniform prediction has cost exactly `log |Ω| - H_α(μ)` on every translate. -/
theorem renyiDiv_translate_unifLaw {σ : ι → Ω → Ω} (h : RegularFamily σ) {μ : Ω → ℝ}
    (hμ : IsLaw μ) {α : ℝ≥0∞} (hα : α ≠ 0) (i : ι) :
    renyiDiv α (μ ∘ σ i) (unifLaw Ω) =
      ENNReal.ofReal (logb 2 (Fintype.card Ω) - renyiEnt α μ) := by
  rw [renyiDiv_unifLaw (h.isLaw_comp hμ i) hα, h.renyiEnt_comp]

/-- **The Rényi radius of the translates**: `inf_Q sup_i D_α(μ ∘ σ i ‖ Q) = log |Ω| - H_α(μ)`,
for every order `0 < α ≤ ∞`, the infimum running over all laws `Q`. -/
theorem minimax_translates {σ : ι → Ω → Ω} (h : RegularFamily σ) {μ : Ω → ℝ} (hμ : IsLaw μ)
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    ⨅ Q : {Q : Ω → ℝ // IsLaw Q}, ⨆ i, renyiDiv α (μ ∘ σ i) Q.1 =
      ENNReal.ofReal (logb 2 (Fintype.card Ω) - renyiEnt α μ) := by
  have := law_nonempty hμ
  apply le_antisymm
  · refine iInf_le_of_le ⟨unifLaw Ω, unifLaw_isLaw⟩ (iSup_le fun i => ?_)
    rw [renyiDiv_translate_unifLaw h hμ hα]
  · refine le_iInf fun Q => ?_
    obtain ⟨i, hi⟩ := exists_translate_ge h hμ Q.2 hα
    exact hi.trans (le_iSup (fun i => renyiDiv α (μ ∘ σ i) Q.1) i)

end Irrev.Cap
