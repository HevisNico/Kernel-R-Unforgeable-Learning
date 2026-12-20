import IrrevShareMixTotal
import IrrevShareModel

/-! # Two ways to use a large atom: (dom), the bound on every draw and (below)

`shared.tex`, section "Two ways to use a large atom":

> For a positive atom `s` write `h_s = log(1/π_s)`. Each marginal `P_{x,I_j}` dominates
> `π_s P^s_{x,I_j}`. Multiplying over interiors using conditional independence gives
>   `P^s_{x,I} ≤ 2^{r h_s} Q_{x,I}`.   (dom)
>
> A bound on every draw. If `h_s ≤ b_k` for all atoms, the mixture also satisfies (dom) with
> `h_s` replaced by `b_k`. One can save one factor by bounding only the first `r - 1` factors in
> each component and averaging the last. For `r = 0` the divergence on `I` is zero. Hence
> `D_α(P_{x,I} ‖ Q_{x,I}) ≤ (r-1)_+ b_k` (`0 < α ≤ ∞`). [...] Every source obtained from
> `⌊b_k⌋` fair bits has this atom bound, even after deterministic processing.
>
> A bound on just one draw. Suppose `0 < α < 1`. Choose a most probable atom `*` and let
> `h_* = -log π_*`. Since `P_{x,I} ≥ π_* P^*_{x,I}`, raising to `α` and dividing the logarithm
> by `α - 1 < 0` gives
>   `D_α(P_{x,I} ‖ Q_{x,I}) ≤ D_α(P^*_{x,I} ‖ Q_{x,I}) + α h_*/(1-α) ≤ (r + α/(1-α)) h_*`. (below)

The setting is that of `IrrevShareMixTotal`: the mixture of products `P = mixLaw w μ`, the
product of its marginals `Q = margProd w μ`, `r = |ι|` blocks. Divergences are `renyiDiv` of
`IrrevCapRenyi` (with value `⊤` when infinite).

## Main results
* `renyiDivReal_le_of_le_mul`, `renyiDiv_le_of_le_mul`: if `μ ≤ c ν` pointwise then
  `D_α(μ ‖ ν) ≤ log c` at every order `0 < α ≤ ∞` (this replaces the monotonicity in the order
  used by the paper: `D_α ≤ D_∞ ≤ log c`).
* `pow_mul_prodLaw_le_margProd`: **eq. (dom)**, `w_s^r P^s ≤ Q`; `renyiDiv_prodLaw_le_dom`:
  `D_α(P^s ‖ Q) ≤ r h_s`.
* `mixLaw_le_margProd`: if `2^{-b} ≤ w_s` for every atom, then `P ≤ 2^{(r-1)_+ b} Q`;
  `renyiDiv_mixLaw_le_draw`: **the bound on every draw**, `D_α(P ‖ Q) ≤ (r-1)_+ b` for
  `0 < α ≤ ∞`.
* `bitBudget_atom`, `renyiDiv_mixLaw_le_bitBudget`: under `bitBudget b` every atom is at least
  `2^{-⌊b⌋}`, so `D_α(P ‖ Q) ≤ (r-1)_+ ⌊b⌋`.
* `renyiDiv_mixLaw_le_below_component` and `renyiDiv_mixLaw_le_below`: **eq. (below)**, for
  `0 < α < 1` and any positive atom `s₀` (`h = -log w_{s₀}`),
  `D_α(P ‖ Q) ≤ D_α(P^{s₀} ‖ Q) + α h/(1-α) ≤ (r + α/(1-α)) h`; `renyiDiv_mixLaw_le_below_max`
  takes a most probable atom, `h_* = -log max_s w_s`.
-/

noncomputable section

namespace Irrev.Share.Mix

open Finset Real Irrev Irrev.Cap
open scoped ENNReal

/-! ## Pointwise domination bounds every divergence -/

section Domination

variable {Ω : Type*} [Fintype Ω]

/-- `x^a (x/c)^(1-a) = x c^(a-1)`. -/
theorem rpow_mul_div_rpow {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (a : ℝ) :
    x ^ a * (x / c) ^ (1 - a) = x * c ^ (a - 1) := by
  rw [div_rpow hx.le hc.le, ← mul_div_assoc, ← rpow_add hx, show a + (1 - a) = 1 by ring,
    rpow_one, div_eq_mul_inv, ← rpow_neg hc.le, neg_sub]

/-- If `μ ≤ c ν` pointwise, every Rényi divergence `D_α(μ ‖ ν)` is at most `log c`. -/
theorem renyiDivReal_le_of_le_mul {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : ∀ y, 0 ≤ ν y) {c : ℝ}
    (hc : 0 < c) (hle : ∀ y, μ y ≤ c * ν y) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDivReal α μ ν ≤ logb 2 c := by
  have hdiv : ∀ y, μ y / c ≤ ν y := fun y => (div_le_iff₀' hc).2 (hle y)
  have hsupp : ∀ y, 0 < μ y → 0 < ν y := fun y hy => (div_pos hy hc).trans_le (hdiv y)
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · rw [renyiDivReal_top]
    have := Predict.law_nonempty hμ
    obtain ⟨y₀, hy₀⟩ := Predict.law_exists_pos hμ
    have hpos : 0 < ⨆ y, μ y / ν y :=
      (div_pos hy₀ (hsupp y₀ hy₀)).trans_le (Predict.le_iSup_fin (fun y => μ y / ν y) y₀)
    exact logb_le_logb_of_le one_lt_two hpos
      (ciSup_le fun y => div_le_of_le_mul₀ (hν y) hc.le (hle y))
  · rw [renyiDivReal_one]
    calc ∑ y, μ y * logb 2 (μ y / ν y) ≤ ∑ y, μ y * logb 2 c := by
          refine sum_le_sum fun y _ => ?_
          rcases (hμ.nonneg y).eq_or_lt with h | h
          · rw [← h]; simp
          · exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two
              (div_pos h (hsupp y h)) (div_le_of_le_mul₀ (hν y) hc.le (hle y))) h.le
      _ = logb 2 c := by rw [← sum_mul, hμ.sum_eq_one, one_mul]
  · rw [renyiDivReal_ofReal ha0 ha1.ne]
    have key : c ^ (a - 1) ≤ powSum a μ ν := by
      calc c ^ (a - 1) = ∑ y, μ y * c ^ (a - 1) := by rw [← sum_mul, hμ.sum_eq_one, one_mul]
        _ ≤ powSum a μ ν := by
          refine sum_le_sum fun y _ => ?_
          rcases (hμ.nonneg y).eq_or_lt with h | h
          · rw [← h, zero_mul]
            exact mul_nonneg (rpow_nonneg le_rfl a) (rpow_nonneg (hν y) _)
          · rw [← rpow_mul_div_rpow h hc a]
            exact mul_le_mul_of_nonneg_left (rpow_le_rpow (div_pos h hc).le (hdiv y)
              (by linarith)) (rpow_nonneg h.le a)
    have hlog : (a - 1) * logb 2 c ≤ logb 2 (powSum a μ ν) := by
      rw [← logb_rpow_eq_mul_logb_of_pos hc]
      exact logb_le_logb_of_le one_lt_two (rpow_pos_of_pos hc _) key
    have hneg : (a - 1)⁻¹ ≤ 0 := inv_nonpos.2 (by linarith)
    have := mul_le_mul_of_nonpos_left hlog hneg
    rwa [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at this
  · rw [renyiDivReal_ofReal (by linarith) ha1.ne']
    have key : powSum a μ ν ≤ c ^ (a - 1) := by
      calc powSum a μ ν ≤ ∑ y, μ y * c ^ (a - 1) := by
            refine sum_le_sum fun y _ => ?_
            rcases (hμ.nonneg y).eq_or_lt with h | h
            · rw [← h, zero_mul, zero_rpow (by linarith), zero_mul]
            · rw [← rpow_mul_div_rpow h hc a]
              exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (div_pos h hc) (hdiv y)
                (by linarith)) (rpow_nonneg h.le a)
        _ = c ^ (a - 1) := by rw [← sum_mul, hμ.sum_eq_one, one_mul]
    have hlog : logb 2 (powSum a μ ν) ≤ (a - 1) * logb 2 c := by
      rw [← logb_rpow_eq_mul_logb_of_pos hc]
      exact logb_le_logb_of_le one_lt_two (powSum_pos hμ hν hsupp a) key
    have hpos : 0 ≤ (a - 1)⁻¹ := inv_nonneg.2 (by linarith)
    have := mul_le_mul_of_nonneg_left hlog hpos
    rwa [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at this

/-- If `μ ≤ c ν` pointwise, then `D_α(μ ‖ ν) ≤ log c` at every order `0 < α ≤ ∞`. -/
theorem renyiDiv_le_of_le_mul {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : ∀ y, 0 ≤ ν y) {c : ℝ}
    (hc : 0 < c) (hle : ∀ y, μ y ≤ c * ν y) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDiv α μ ν ≤ ENNReal.ofReal (logb 2 c) := by
  have hsupp : ∀ y, 0 < μ y → 0 < ν y := fun y hy =>
    (div_pos hy hc).trans_le ((div_le_iff₀' hc).2 (hle y))
  rw [renyiDiv_eq_ofReal hμ hν hsupp]
  exact ENNReal.ofReal_le_ofReal (renyiDivReal_le_of_le_mul hμ hν hc hle hα)

end Domination

/-! ## Mixtures of products -/

section Mixture

variable {σ : Type*} [Fintype σ] {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, Fintype (Ω j)] {w : σ → ℝ} {μ : σ → ∀ j, Ω j → ℝ}

omit [DecidableEq ι] in
/-- **Eq. (dom).** `w_s^r P^s ≤ Q`: every marginal dominates `w_s` times the component. -/
theorem pow_mul_prodLaw_le_margProd (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) (s : σ)
    (y : ∀ j, Ω j) : w s ^ Fintype.card ι * prodLaw (μ s) y ≤ margProd w μ y := by
  rw [margProd, prodLaw, prodLaw, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun j _ => mul_nonneg (hw.nonneg s) ((hμ s j).nonneg _))
    fun j _ => le_margLaw hw hμ s j (y j)

/-- **Eq. (dom)** for divergences: `D_α(P^s ‖ Q) ≤ r h_s` with `h_s = -log w_s`, at every
order. -/
theorem renyiDiv_prodLaw_le_dom (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) {s : σ}
    (hs : 0 < w s) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDiv α (prodLaw (μ s)) (margProd w μ) ≤
      ENNReal.ofReal (Fintype.card ι * -logb 2 (w s)) := by
  have hc : 0 < (w s)⁻¹ ^ Fintype.card ι := pow_pos (inv_pos.2 hs) _
  have h := renyiDiv_le_of_le_mul (prodLaw_isLaw (hμ s)) (margProd_isLaw hw hμ).nonneg hc
    (fun y => by
      have := pow_mul_prodLaw_le_margProd hw hμ s y
      rw [inv_pow]
      exact (le_inv_mul_iff₀ (pow_pos hs _)).2 this) hα
  rwa [logb_pow, logb_inv] at h

/-- The domination on every draw: if every atom of `w` is at least `2^{-b}`, then
`P ≤ 2^{(r-1)_+ b} Q`. Only the first `r - 1` factors of each component are bounded; the last
one is averaged. -/
theorem mixLaw_le_margProd (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) {b : ℝ}
    (hb : ∀ s, 0 < w s → (2 : ℝ) ^ (-b) ≤ w s) (y : ∀ j, Ω j) :
    mixLaw w μ y ≤ (2 : ℝ) ^ (((Fintype.card ι - 1 : ℕ) : ℝ) * b) * margProd w μ y := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · simp [mixLaw, margProd, prodLaw, hw.sum_eq_one]
  have hK : (2 : ℝ) ^ (((Fintype.card ι - 1 : ℕ) : ℝ) * b) =
      ((2 : ℝ) ^ b) ^ (Fintype.card ι - 1) := by
    rw [mul_comm, rpow_mul (by norm_num), rpow_natCast]
  rw [hK]
  set K := ((2 : ℝ) ^ b) ^ (Fintype.card ι - 1) with hKdef
  have hE : #(univ.erase i) = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ]
  have each : ∀ s, w s * prodLaw (μ s) y ≤
      K * (w s * μ s i (y i) * ∏ j ∈ univ.erase i, margLaw w μ j (y j)) := by
    intro s
    rcases (hw.nonneg s).eq_or_lt with h | h
    · rw [← h]; simp
    have hinv : (w s)⁻¹ ≤ (2 : ℝ) ^ b := by
      have := hb s h
      rw [rpow_neg (by norm_num)] at this
      exact (inv_le_comm₀ h (rpow_pos_of_pos two_pos b)).2 this
    have hprod : ∏ j ∈ univ.erase i, μ s j (y j) ≤
        (w s)⁻¹ ^ (Fintype.card ι - 1) * ∏ j ∈ univ.erase i, margLaw w μ j (y j) := by
      rw [← hE, ← prod_const, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun j _ => (hμ s j).nonneg _)
        fun j _ => (le_inv_mul_iff₀ h).2 (le_margLaw hw hμ s j (y j))
    have hpow : (w s)⁻¹ ^ (Fintype.card ι - 1) ≤ K :=
      pow_le_pow_left₀ (inv_nonneg.2 h.le) hinv _
    have hM : 0 ≤ ∏ j ∈ univ.erase i, margLaw w μ j (y j) :=
      prod_nonneg fun j _ => (margLaw_isLaw hw hμ j).nonneg _
    rw [prodLaw, ← mul_prod_erase _ _ (mem_univ i)]
    calc w s * (μ s i (y i) * ∏ j ∈ univ.erase i, μ s j (y j))
        ≤ w s * (μ s i (y i) * ((w s)⁻¹ ^ (Fintype.card ι - 1) *
            ∏ j ∈ univ.erase i, margLaw w μ j (y j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod ((hμ s i).nonneg _)) h.le
      _ ≤ w s * (μ s i (y i) * (K * ∏ j ∈ univ.erase i, margLaw w μ j (y j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow hM) ((hμ s i).nonneg _)) h.le
      _ = K * (w s * μ s i (y i) * ∏ j ∈ univ.erase i, margLaw w μ j (y j)) := by ring
  calc mixLaw w μ y ≤ ∑ s, K * (w s * μ s i (y i) * ∏ j ∈ univ.erase i, margLaw w μ j (y j)) :=
        sum_le_sum fun s _ => each s
    _ = K * margProd w μ y := by
        rw [← mul_sum, ← sum_mul, margProd, prodLaw, ← mul_prod_erase _ _ (mem_univ i)]
        rfl

/-- **The bound on every draw.** If every atom of `w` is at least `2^{-b}`, then
`D_α(P ‖ Q) ≤ (r-1)_+ b` at every order `0 < α ≤ ∞`. -/
theorem renyiDiv_mixLaw_le_draw (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) {b : ℝ}
    (hb : ∀ s, 0 < w s → (2 : ℝ) ^ (-b) ≤ w s) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDiv α (mixLaw w μ) (margProd w μ) ≤
      ENNReal.ofReal (((Fintype.card ι - 1 : ℕ) : ℝ) * b) := by
  have h := renyiDiv_le_of_le_mul (mixLaw_isLaw hw hμ) (margProd_isLaw hw hμ).nonneg
    (rpow_pos_of_pos two_pos _) (mixLaw_le_margProd hw hμ hb) hα
  rwa [logb_rpow two_pos (by norm_num)] at h

/-- The single-component step of (below): `P ≥ w_{s₀} P^{s₀}`, raised to the power `α < 1`,
gives `D_α(P ‖ Q) ≤ D_α(P^{s₀} ‖ Q) + α h/(1-α)` with `h = -log w_{s₀}`. -/
theorem renyiDiv_mixLaw_le_below_component (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j))
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {s₀ : σ} (hs₀ : 0 < w s₀) :
    renyiDiv (ENNReal.ofReal a) (mixLaw w μ) (margProd w μ) ≤
      renyiDiv (ENNReal.ofReal a) (prodLaw (μ s₀)) (margProd w μ) +
        ENNReal.ofReal (a * -logb 2 (w s₀) / (1 - a)) := by
  have hP := mixLaw_isLaw hw hμ
  have hL := prodLaw_isLaw (hμ s₀)
  have hQ := margProd_isLaw hw hμ
  have hsuppP : ∀ y, 0 < mixLaw w μ y → 0 < margProd w μ y := fun y hy =>
    prod_pos fun j _ => margLaw_pos hw hμ hy j
  have hsuppL : ∀ y, 0 < prodLaw (μ s₀) y → 0 < margProd w μ y := fun y hy =>
    (mul_pos (pow_pos hs₀ _) hy).trans_le (pow_mul_prodLaw_le_margProd hw hμ s₀ y)
  rw [renyiDiv_eq_ofReal hP hQ.nonneg hsuppP, renyiDiv_eq_ofReal hL hQ.nonneg hsuppL]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [renyiDivReal_ofReal ha0 ha1.ne, renyiDivReal_ofReal ha0 ha1.ne]
  have hge : ∀ y, w s₀ * prodLaw (μ s₀) y ≤ mixLaw w μ y := fun y =>
    single_le_sum (f := fun s => w s * prodLaw (μ s) y)
      (fun s _ => mul_nonneg (hw.nonneg s) (prodLaw_nonneg (fun j => (hμ s j).nonneg) y))
      (mem_univ s₀)
  have hpow : w s₀ ^ a * powSum a (prodLaw (μ s₀)) (margProd w μ) ≤
      powSum a (mixLaw w μ) (margProd w μ) := by
    rw [powSum, powSum, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_assoc, ← mul_rpow hs₀.le (hL.nonneg y)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (mul_nonneg hs₀.le (hL.nonneg y)) (hge y)
      ha0.le) (rpow_nonneg (hQ.nonneg y) _)
  have hLpos := powSum_pos hL hQ.nonneg hsuppL a
  have hlog : a * logb 2 (w s₀) + logb 2 (powSum a (prodLaw (μ s₀)) (margProd w μ)) ≤
      logb 2 (powSum a (mixLaw w μ) (margProd w μ)) := by
    rw [← logb_rpow_eq_mul_logb_of_pos hs₀, ← logb_mul (rpow_pos_of_pos hs₀ a).ne' hLpos.ne']
    exact logb_le_logb_of_le one_lt_two (mul_pos (rpow_pos_of_pos hs₀ a) hLpos) hpow
  have hneg : (a - 1)⁻¹ ≤ 0 := inv_nonpos.2 (by linarith)
  have h := mul_le_mul_of_nonpos_left hlog hneg
  have e : (a - 1)⁻¹ * (a * logb 2 (w s₀) + logb 2 (powSum a (prodLaw (μ s₀)) (margProd w μ))) =
      (a - 1)⁻¹ * logb 2 (powSum a (prodLaw (μ s₀)) (margProd w μ)) +
        a * -logb 2 (w s₀) / (1 - a) := by
    have : a - 1 ≠ 0 := by linarith
    have : 1 - a ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- **Eq. (below).** For `0 < α < 1` and a positive atom `s₀` with `h = -log w_{s₀}`:
`D_α(P ‖ Q) ≤ (r + α/(1-α)) h`. -/
theorem renyiDiv_mixLaw_le_below (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j))
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {s₀ : σ} (hs₀ : 0 < w s₀) :
    renyiDiv (ENNReal.ofReal a) (mixLaw w μ) (margProd w μ) ≤
      ENNReal.ofReal ((Fintype.card ι + a / (1 - a)) * -logb 2 (w s₀)) := by
  have hh : 0 ≤ -logb 2 (w s₀) :=
    neg_nonneg.2 (logb_nonpos one_lt_two hs₀.le (Predict.law_le_one hw s₀))
  have hα : ENNReal.ofReal a ≠ 0 := by simpa using ha0
  refine (renyiDiv_mixLaw_le_below_component hw hμ ha0 ha1 hs₀).trans ?_
  refine (add_le_add (renyiDiv_prodLaw_le_dom hw hμ hs₀ hα) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hh)
    (div_nonneg (mul_nonneg ha0.le hh) (by linarith))]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- **Eq. (below)** with a most probable atom: `h_* = -log max_s w_s`. -/
theorem renyiDiv_mixLaw_le_below_max (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j))
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    renyiDiv (ENNReal.ofReal a) (mixLaw w μ) (margProd w μ) ≤
      ENNReal.ofReal ((Fintype.card ι + a / (1 - a)) * -logb 2 (maxAtom w)) := by
  have := Predict.law_nonempty hw
  obtain ⟨s₀, hs₀⟩ := Predict.exists_iSup_eq w
  have hpos : 0 < w s₀ := hs₀ ▸ maxAtom_pos hw
  rw [maxAtom, hs₀]
  exact renyiDiv_mixLaw_le_below hw hμ ha0 ha1 hpos

end Mixture

/-! ## The bit budget -/

section BitBudget

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ j, Fintype (Ω j)]

/-- Under `bitBudget b`, every positive atom of the signal is at least `2^{-⌊b⌋}`. -/
theorem bitBudget_atom {b : ℝ} {N : ℕ} {w : Fin N → ℝ} (hB : bitBudget b N w) (s : Fin N)
    (hs : 0 < w s) : (2 : ℝ) ^ (-(⌊b⌋₊ : ℝ)) ≤ w s := by
  obtain ⟨j, hj⟩ := hB s
  rw [hj] at hs ⊢
  have h2 : (0 : ℝ) < 2 ^ ⌊b⌋₊ := by positivity
  have hj0 : 0 < j := Nat.cast_pos.1 ((div_pos_iff_of_pos_right h2).1 hs)
  rw [rpow_neg (by norm_num), rpow_natCast, ← one_div]
  exact div_le_div_of_nonneg_right (Nat.one_le_cast.2 hj0) h2.le

/-- **The bound on every draw** under the bit budget: a signal made of `⌊b⌋` fair bits gives
`D_α(P ‖ Q) ≤ (r-1)_+ ⌊b⌋` at every order `0 < α ≤ ∞`. -/
theorem renyiDiv_mixLaw_le_bitBudget {b : ℝ} {N : ℕ} {w : Fin N → ℝ}
    {μ : Fin N → ∀ j, Ω j → ℝ} (hB : bitBudget b N w) (hw : IsLaw w)
    (hμ : ∀ s j, IsLaw (μ s j)) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDiv α (mixLaw w μ) (margProd w μ) ≤
      ENNReal.ofReal (((Fintype.card ι - 1 : ℕ) : ℝ) * ⌊b⌋₊) :=
  renyiDiv_mixLaw_le_draw hw hμ (bitBudget_atom hB) hα

end BitBudget

end Irrev.Share.Mix
