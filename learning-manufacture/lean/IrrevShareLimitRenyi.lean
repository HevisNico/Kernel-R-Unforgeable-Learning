import IrrevShareLimitPredict
import IrrevShareMixTail

/-!
# Prediction under entropy budgets: the orders `α < 1` and `α = 1`

"When does shared randomness change what a graph can hide?", sections "Two ways to use a large
atom" and "Entropy and prediction bounds". With the product-of-marginals predictor
`Q_x = (⊗_j P_{x,I_j}) ⊗ U_M` of `IrrevShareLimitPredict`, Lemma 4 reduces the prediction risk
to `D_α(P_{x,I} ‖ ⊗_j P_{x,I_j})`, the divergence of a mixture over the signal of products over
the `r` retained interiors from the product of its marginals (`renyiDiv_keptPred_eq_mix`):

* for `0 < α < 1`, eq. (below) and Lemma 9 bound it by `(r + α/(1-α)) h_* ≤ (r + α/(1-α)) b`
  under `H_β(S) ≤ b`, for every order `β` of the budget;
* for `α = 1`, eq. (total) bounds it by `(r - 1)_+ H(S)`.

After merging, either `r ≤ 1` (then `P_{x,I} = ⊗_j P_{x,I_j}`) or two removed blocks have more
than `k` sites together, so `k < n` and `r ≤ 3n/k` (`card_keptLabels_le_three`). Hence

* `predSh_le_below`: `P_{α,R,k}(G) ≤ C_α (s_{a,k}(G) + 2 (D+1)^R a) + (3 + α/(1-α)) b / k` for
  `0 < α < 1` under `H_β(S) ≤ b`, every `β`;
* `predSh_one_le_total`: `P_{1,R,k}(G) ≤ C_1 (s_{a,k}(G) + 2 (D+1)^R a) + 2 b / k` under every
  budget forcing `H(S) ≤ b`.

## Main results
* `renyiDivReal_extPred_readL`: extending two laws of the readings of the interiors by the same
  uniform factor does not change their Rényi divergence (orders `0 < α < ∞`).
* `theorem1_prediction_renyi_below`: **Theorem 1, first row, column `H_β`, orders `0 < α < 1`**:
  under `H_β(S) ≤ b_k` with any `β > 0`, `b_k ≥ 0` and `b_k = o(k)`, the limit of the prediction
  risk is `C_α θ(𝒢)`.
* `theorem1_prediction_one`, `theorem1_prediction_renyi_one`: **Theorem 1, first row, order
  `α = 1`**, under every budget forcing `H(S) ≤ b_k = o(k)`, in particular `H_β(S) ≤ b_k` with
  `0 < β ≤ 1`.
-/

noncomputable section

namespace Irrev.Share.Limit

open Finset Filter Topology Real Irrev Irrev.Cap Irrev.Positive Irrev.Share.Mix
open Irrev.Cap.Upper hiding renyiDiv maxDiv
open scoped ENNReal

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Counting the retained blocks -/

section Count

variable {k : ℕ} {c : V → V} {S : Finset V}

/-- After merging, two retained blocks have more than `k` sites together, so `k < n`. -/
theorem lt_card_of_two_le (hM : IsMerged k c S) (h2 : 2 ≤ #(keptLabels c S)) :
    k < Fintype.card V := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < #(keptLabels c S))
  have h3 : Fintype.card V = ∑ l, #(block c l) :=
    card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)
  have h4 : ∑ l ∈ {i, j}, #(block c l) ≤ ∑ l, #(block c l) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair hij] at h4
  have := hM i hi j hj hij
  omega

/-- After merging, `r ≤ 3n/k` as soon as `r ≥ 2`. -/
theorem card_keptLabels_le_three (hM : IsMerged k c S) (hk : 1 ≤ k)
    (h2 : 2 ≤ #(keptLabels c S)) :
    (#(keptLabels c S) : ℝ) ≤ 3 * Fintype.card V / k ∧ (1 : ℝ) ≤ Fintype.card V / k := by
  have hlt := lt_card_of_two_le hM h2
  have hmul := card_keptLabels_mul_le hM
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · rw [le_div_iff₀ hk']
    have : #(keptLabels c S) * k ≤ 3 * Fintype.card V := by
      have e : #(keptLabels c S) * k = (#(keptLabels c S) - 1) * k + k := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_left k (by omega)
      omega
    exact_mod_cast this
  · rw [le_div_iff₀ hk', one_mul]
    exact_mod_cast hlt.le

end Count

/-! ## Extending laws of the readings by a uniform factor -/

section Extend

variable (G : SimpleGraph V) (R : ℕ) (c : V → V) (L : Finset V)
  {F Q' : ({i // i ∈ L} → Config V) → ℝ}

theorem powSum_extPred_readL (hF0 : ∀ z, 0 ≤ F z) (hQ0 : ∀ z, 0 ≤ Q' z)
    (hF : ∀ z, (∀ y, readL G R c L y ≠ z) → F z = 0) {a : ℝ} (ha : 0 < a) :
    powSum a (extPred (L.biUnion (interior G R c)) fun y => F (readL G R c L y))
        (extPred (L.biUnion (interior G R c)) fun y => Q' (readL G R c L y)) =
      powSum a F Q' := by
  set s : ℝ := ((2 : ℝ) ^ #(L.biUnion (interior G R c))ᶜ)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hss : s ^ a * s ^ (1 - a) = s := by rw [← rpow_add hs0, add_sub_cancel, rpow_one]
  have hterm : ∀ y, (s * F (readL G R c L y)) ^ a * (s * Q' (readL G R c L y)) ^ (1 - a) =
      s * (F (readL G R c L y) ^ a * Q' (readL G R c L y) ^ (1 - a)) := by
    intro y
    rw [mul_rpow hs0.le (hF0 _), mul_rpow hs0.le (hQ0 _)]
    calc s ^ a * F (readL G R c L y) ^ a * (s ^ (1 - a) * Q' (readL G R c L y) ^ (1 - a))
        = (s ^ a * s ^ (1 - a)) * (F (readL G R c L y) ^ a * Q' (readL G R c L y) ^ (1 - a)) := by
          ring
      _ = _ := by rw [hss]
  unfold powSum extPred
  rw [← hs, sum_congr rfl fun y _ => hterm y, ← mul_sum,
    sum_readL G R c L (fun z => F z ^ a * Q' z ^ (1 - a))
      (fun z hz => by rw [hF z hz, zero_rpow ha.ne', zero_mul]),
    ← mul_assoc, hs, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Extension by a uniform factor.** For laws of the readings of the interiors with labels in
`L`, `D_α(F ⊗ U_M ‖ Q' ⊗ U_M) = D_α(F ‖ Q')` for `0 < α < ∞` (real formulas), where `F` vanishes
off the range of the readings. -/
theorem renyiDivReal_extPred_readL (hF0 : ∀ z, 0 ≤ F z) (hQ0 : ∀ z, 0 ≤ Q' z)
    (hF : ∀ z, (∀ y, readL G R c L y ≠ z) → F z = 0) {α : ℝ≥0∞} (hα0 : α ≠ 0)
    (hαt : α ≠ ⊤) :
    renyiDivReal α (extPred (L.biUnion (interior G R c)) fun y => F (readL G R c L y))
        (extPred (L.biUnion (interior G R c)) fun y => Q' (readL G R c L y)) =
      renyiDivReal α F Q' := by
  rcases order_cases hα0 with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · exact absurd rfl hαt
  · rw [renyiDivReal_one, renyiDivReal_one]
    set s : ℝ := ((2 : ℝ) ^ #(L.biUnion (interior G R c))ᶜ)⁻¹ with hs
    have hs0 : 0 < s := by positivity
    unfold extPred
    rw [← hs]
    have hterm : ∀ y, s * F (readL G R c L y) *
        logb 2 (s * F (readL G R c L y) / (s * Q' (readL G R c L y))) =
        s * (F (readL G R c L y) * logb 2 (F (readL G R c L y) / Q' (readL G R c L y))) := by
      intro y
      rw [mul_div_mul_left _ _ hs0.ne']
      ring
    rw [sum_congr rfl fun y _ => hterm y, ← mul_sum,
      sum_readL G R c L (fun z => F z * logb 2 (F z / Q' z))
        (fun z hz => by rw [hF z hz, zero_mul]),
      ← mul_assoc, hs, inv_mul_cancel₀ (by positivity), one_mul]
  · rw [renyiDivReal_ofReal ha0 ha1.ne, renyiDivReal_ofReal ha0 ha1.ne,
      powSum_extPred_readL G R c L hF0 hQ0 hF ha0]
  · rw [renyiDivReal_ofReal (by linarith) ha1.ne', renyiDivReal_ofReal (by linarith) ha1.ne',
      powSum_extPred_readL G R c L hF0 hQ0 hF (by linarith)]

variable {G R c L} {N : ℕ} {w : Fin N → ℝ} {T : Fin N → LocalDynamics G R}
  {P : Config V → Config V → ℝ}

theorem margProd_compLawL (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) : margProd w (compLawL G R c L T x) =
      prodLaw fun i : {i // i ∈ L} => pushLaw (restr (interior G R c i)) (P x) := by
  unfold margProd
  congr 1
  funext i
  exact (pushLaw_restr_mixL hPdef x i).symm

/-- **The reduction to the readings.** For a mixture of local dynamics and `0 < α < ∞`,
`D_α(P_{x,I} ⊗ U_M ‖ (⊗_{j ∈ L} P_{x,I_j}) ⊗ U_M)` is the divergence of the mixture of products
`P_{x,I}` from the product of its marginals. -/
theorem renyiDiv_keptPred_eq_mix (hw : IsLaw w)
    (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (x : Config V) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαt : α ≠ ⊤) :
    renyiDiv α (Moment.keptPred P (L.biUnion (interior G R c)) x) (prodPred G R c L P x) =
      renyiDiv α (mixLaw w (compLawL G R c L T x)) (margProd w (compLawL G R c L T x)) := by
  have hμ := compLawL_isLaw G R c L T x
  have hK : Moment.keptPred P (L.biUnion (interior G R c)) x =
      extPred (L.biUnion (interior G R c)) fun y => mixLaw w (compLawL G R c L T x)
        (readL G R c L y) := by
    funext y
    rw [keptPred_eq_extPred]
    unfold extPred
    rw [← pushLaw_readL G R c L P x y, pushLaw_readL_mix hPdef]
  have hQ : prodPred G R c L P x =
      extPred (L.biUnion (interior G R c)) fun y => margProd w (compLawL G R c L T x)
        (readL G R c L y) := by
    funext y
    unfold prodPred extPred
    rw [prodCyl_eq, margProd_compLawL hPdef]
  have h2 : (0 : ℝ) < 2 ^ #(L.biUnion (interior G R c))ᶜ := by positivity
  have hKpos : ∀ y, 0 < Moment.keptPred P (L.biUnion (interior G R c)) x y := fun y =>
    mul_pos (inv_pos.2 h2) (cylMass_pos hP x _ y)
  have hKsum : ∑ y, Moment.keptPred P (L.biUnion (interior G R c)) x y = 1 := by
    unfold Moment.keptPred
    rw [← mul_sum, sum_cylMass_eq hsum, inv_mul_cancel₀ h2.ne']
  obtain ⟨hQpos, -⟩ := prodPred_isLaw G R c L P x hP hsum
  have hmix := mixLaw_isLaw hw hμ
  have hmarg := margProd_isLaw hw hμ
  have hF : ∀ z, (∀ y, readL G R c L y ≠ z) → mixLaw w (compLawL G R c L T x) z = 0 := by
    intro z hz
    rw [← pushLaw_readL_mix hPdef]
    unfold pushLaw
    exact sum_eq_zero fun y hy => absurd (mem_filter.1 hy).2 (hz y)
  rw [renyiDiv_eq_ofReal ⟨fun y => (hKpos y).le, hKsum⟩ (fun y => (hQpos y).le)
      (fun y _ => hQpos y),
    renyiDiv_eq_ofReal hmix hmarg.nonneg (fun y hy => prod_pos fun j _ => margLaw_pos hw hμ hy j),
    hK, hQ, renyiDivReal_extPred_readL G R c L hmix.nonneg hmarg.nonneg hF hα0 hαt]

end Extend

/-! ## The divergence of the predictor -/

section Bounds

variable {G : SimpleGraph V} {R : ℕ} {c : V → V} {P : Config V → Config V → ℝ}
  {ρ : Config V → ℝ} {p : ℝ}

/-- Lemma 4 for the product-of-marginals predictor of a shared system, under any budget. -/
theorem renyiDiv_prodPred_le_kept (hp0 : 0 < p) (hp : p < 1 / 2) {B : SignalBudget}
    (h : IsSharedSystem G R p B P ρ) (L : Finset V) {α : ℝ≥0∞} (hα : α ≠ 0) (x : Config V) :
    IsLaw (prodPred G R c L P x) ∧
      renyiDiv α (P x) (prodPred G R c L P x) ≤
        renyiDiv α (Moment.keptPred P (L.biUnion (interior G R c)) x) (prodPred G R c L P x) +
          ENNReal.ofReal (capAlpha α p * #(L.biUnion (interior G R c))ᶜ) := by
  obtain ⟨-, -, -, -, -, -, hη, -⟩ := exists_mix_of_shared h hp.le
  have hP := h.pos hp0 (by linarith)
  have hsum := h.row.2
  exact ⟨(prodPred_isLaw G R c L P x hP hsum).2, renyiDiv_extPred_le hP hsum hη hp0 hp.le _
    (prodCyl_pos G R c L P x hP) (fun y y' hyy => prodCyl_congr G R c L P x hyy) hα x⟩

/-- With at most one retained block the predictor is exact on `I`: `P_{x,I} = ⊗_j P_{x,I_j}`. -/
theorem renyiDiv_keptPred_le_zero (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1)
    {L : Finset V} (hL : #L ≤ 1) (x : Config V) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDiv α (Moment.keptPred P (L.biUnion (interior G R c)) x) (prodPred G R c L P x) ≤ 0 := by
  have heq : ∀ y, cylMass P x (L.biUnion (interior G R c)) y = prodCyl G R c L P x y := by
    intro y
    rcases L.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp [prodCyl, cylMass_empty_eq hsum]
    · have hLj : L = {j} :=
        eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hL i hi j hj⟩
      subst hLj
      simp [prodCyl]
  obtain ⟨-, hQ⟩ := prodPred_isLaw G R c L P x hP hsum
  have h2 : (0 : ℝ) < 2 ^ #(L.biUnion (interior G R c))ᶜ := by positivity
  have hKlaw : IsLaw (Moment.keptPred P (L.biUnion (interior G R c)) x) := by
    refine ⟨fun y => (mul_pos (inv_pos.2 h2) (cylMass_pos hP x _ y)).le, ?_⟩
    unfold Moment.keptPred
    rw [← mul_sum, sum_cylMass_eq hsum, inv_mul_cancel₀ h2.ne']
  have h := renyiDiv_le_of_le_mul hKlaw hQ.nonneg one_pos (fun y => by
    rw [one_mul]
    exact le_of_eq (by unfold Moment.keptPred prodPred extPred; rw [heq])) hα
  rwa [logb_one, ENNReal.ofReal_zero] at h

/-- **Eq. (below) for the predictor.** For `0 < α < 1` under `H_β(S) ≤ b`, any `β > 0`:
`D_α(P_{x,I} ⊗ U_M ‖ (⊗_{j ∈ L} P_{x,I_j}) ⊗ U_M) ≤ (r + α/(1-α)) b` with `r = #L`. -/
theorem renyiDiv_keptPred_le_below (hp : p ≤ 1 / 2) {β : ℝ≥0∞} (hβ : β ≠ 0) {b : ℝ}
    (h : IsSharedSystem G R p (renyiBudget β b) P ρ) (hP : ∀ x y, 0 < P x y) (L : Finset V)
    (x : Config V) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    renyiDiv (ENNReal.ofReal a) (Moment.keptPred P (L.biUnion (interior G R c)) x)
        (prodPred G R c L P x) ≤ ENNReal.ofReal ((#L + a / (1 - a)) * b) := by
  obtain ⟨N, w, T, hw, hB, hPdef, -, -⟩ := exists_mix_of_shared h hp
  rw [renyiDiv_keptPred_eq_mix hw hPdef hP h.row.2 x (by simpa using ha0) ENNReal.ofReal_ne_top]
  refine (renyiDiv_mixLaw_le_below_max hw (compLawL_isLaw G R c L T x) ha0 ha1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [Fintype.card_coe]
  have hq : 0 ≤ a / (1 - a) := div_nonneg ha0.le (by linarith)
  exact mul_le_mul_of_nonneg_left (lemma9_maxAtom hw hβ hB).1 (by positivity)

/-- **Eq. (total) for the predictor.** Under every budget forcing `H(S) ≤ b`:
`D_1(P_{x,I} ⊗ U_M ‖ (⊗_{j ∈ L} P_{x,I_j}) ⊗ U_M) ≤ (r - 1)_+ b` with `r = #L`. -/
theorem renyiDiv_keptPred_le_total (hp : p ≤ 1 / 2) {B : SignalBudget} {b : ℝ}
    (hBH : ∀ (N : ℕ) (w : Fin N → ℝ), IsLaw w → B N w → shannon w ≤ b)
    (h : IsSharedSystem G R p B P ρ) (hP : ∀ x y, 0 < P x y) (L : Finset V) (x : Config V) :
    renyiDiv 1 (Moment.keptPred P (L.biUnion (interior G R c)) x) (prodPred G R c L P x) ≤
      ENNReal.ofReal (((#L - 1 : ℕ) : ℝ) * b) := by
  obtain ⟨N, w, T, hw, hB, hPdef, -, -⟩ := exists_mix_of_shared h hp
  have hμ := compLawL_isLaw G R c L T x
  rw [renyiDiv_keptPred_eq_mix hw hPdef hP h.row.2 x one_ne_zero ENNReal.one_ne_top,
    renyiDiv_eq_ofReal (mixLaw_isLaw hw hμ) (margProd_isLaw hw hμ).nonneg
      (fun y hy => prod_pos fun j _ => margLaw_pos hw hμ hy j), renyiDivReal_one]
  refine ENNReal.ofReal_le_ofReal ((klDiv_mixLaw_le_total hw hμ).trans ?_)
  rw [Fintype.card_coe]
  exact mul_le_mul_of_nonneg_left (hBH N w hw hB) (Nat.cast_nonneg _)

end Bounds

/-! ## Prediction on one graph -/

section OneGraph

variable {G : SimpleGraph V} {R k : ℕ} {p : ℝ}

/-- **Prediction of order `α < 1` under an entropy budget of any order.** Under `H_β(S) ≤ b`,
`b ≥ 0`, `β > 0`, for `k ≥ 1`, `a ≥ 0` and `0 < α < 1`:
`P_{α,R,k}(G) ≤ C_α (s_{a,k}(G) + 2 (D+1)^R a) + (3 + α/(1-α)) b / k`. -/
theorem predSh_le_below [Nonempty V] [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D)
    (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {β : ℝ≥0∞} (hβ : β ≠ 0) {b : ℝ} (hb : 0 ≤ b) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp : p < 1 / 2) :
    predSh G p (renyiBudget β b) R k (ENNReal.ofReal α) ≤
      capAlpha (ENNReal.ofReal α) p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) +
        (3 + α / (1 - α)) * b / k := by
  obtain ⟨c, S, hrem, hMg, -, hM⟩ := lemma2_merged (R := R) hD ha hk
  set L := keptLabels c S with hLdef
  have hI : L.biUnion (interior G R c) = keptInterior G R c S := (keptInterior_eq G R).symm
  set X := sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a with hX
  set q := α / (1 - α) with hqdef
  have hq : 0 ≤ q := div_nonneg hα0.le (by linarith)
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set Y := capAlpha (ENNReal.ofReal α) p * X + (3 + q) * b / k with hY
  have hαne : ENNReal.ofReal α ≠ 0 := by simpa using hα0
  have hXnn : 0 ≤ X := add_nonneg (sAK_nonneg (G := G) a k) (by positivity)
  have hcα := capAlpha_nonneg hp0.le (by linarith : p ≤ 1) hαne
  have hYnn : 0 ≤ Y := by positivity
  have hEnn : 0 ≤ (3 + q) * b * n / k := by positivity
  have hE : ∀ P ρ, IsSharedSystem G R p (renyiBudget β b) P ρ → ∀ x,
      renyiDiv (ENNReal.ofReal α) (Moment.keptPred P (L.biUnion (interior G R c)) x)
        (prodPred G R c L P x) ≤ ENNReal.ofReal ((3 + q) * b * n / k) := by
    intro P ρ hsys x
    have hP := hsys.pos hp0 (by linarith)
    by_cases h2 : 2 ≤ #L
    · obtain ⟨h3, h1⟩ := card_keptLabels_le_three hMg hk h2
      refine (renyiDiv_keptPred_le_below hp.le hβ hsys hP L x hα0 hα1).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hle : (#L : ℝ) + q ≤ 3 * n / k + q * (n / k) := by nlinarith
      calc ((#L : ℝ) + q) * b ≤ (3 * n / k + q * (n / k)) * b := mul_le_mul_of_nonneg_right hle hb
        _ = (3 + q) * b * n / k := by ring
    · exact (renyiDiv_keptPred_le_zero hP hsys.row.2 (by omega) x hαne).trans bot_le
  have hdiv : ∀ P ρ, IsSharedSystem G R p (renyiBudget β b) P ρ → ∀ x,
      IsLaw (panelPred G R c L (localData k P ρ) x) ∧
        renyiDiv (ENNReal.ofReal α) (P x) (panelPred G R c L (localData k P ρ) x) ≤
          ENNReal.ofReal (Y * n) := by
    intro P ρ hsys x
    rw [panelPred_localData x hrem keptLabels_subset hp0 hp hsys]
    obtain ⟨hlaw, hle⟩ := renyiDiv_prodPred_le_kept hp0 hp hsys L hαne x
    refine ⟨hlaw, hle.trans ((add_le_add (hE P ρ hsys x) le_rfl).trans ?_)⟩
    rw [← ENNReal.ofReal_add hEnn (mul_nonneg hcα (Nat.cast_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hI]
    have h1 : capAlpha (ENNReal.ofReal α) p * (#(keptInterior G R c S)ᶜ : ℕ) ≤
        capAlpha (ENNReal.ofReal α) p * (X * n) := mul_le_mul_of_nonneg_left hM hcα
    have e : Y * n = (3 + q) * b * n / k + capAlpha (ENNReal.ofReal α) p * (X * n) := by
      rw [hY]
      ring
    rw [e]
    linarith
  have h := predRisk_le_of_predictor (k := k) (α := ENNReal.ofReal α)
    (C := IsSharedSystem G R p (renyiBudget β b)) _ hdiv
  have h' : ENNReal.ofReal (Y * n) / Fintype.card V = ENNReal.ofReal Y := by
    rw [ENNReal.ofReal_mul hYnn, hn, ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  rw [h'] at h
  unfold predSh
  exact ENNReal.toReal_le_of_le_ofReal hYnn h

/-- **Prediction of order `1` under every budget forcing `H(S) ≤ b`.** For `k ≥ 1`, `a ≥ 0`,
`b ≥ 0`: `P_{1,R,k}(G) ≤ C_1 (s_{a,k}(G) + 2 (D+1)^R a) + 2 b / k`. -/
theorem predSh_one_le_total [Nonempty V] [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D)
    (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {B : SignalBudget} {b : ℝ} (hb : 0 ≤ b)
    (hBH : ∀ (N : ℕ) (w : Fin N → ℝ), IsLaw w → B N w → shannon w ≤ b) (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    predSh G p B R k 1 ≤ capAlpha 1 p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) + 2 * b / k := by
  obtain ⟨c, S, hrem, -, hr, hM⟩ := lemma2_merged (R := R) hD ha hk
  set L := keptLabels c S with hLdef
  have hI : L.biUnion (interior G R c) = keptInterior G R c S := (keptInterior_eq G R).symm
  set X := sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a with hX
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set Y := capAlpha 1 p * X + 2 * b / k with hY
  have hXnn : 0 ≤ X := add_nonneg (sAK_nonneg (G := G) a k) (by positivity)
  have hc1 := capAlpha_nonneg hp0.le (by linarith : p ≤ 1) one_ne_zero
  have hYnn : 0 ≤ Y := by positivity
  have hdiv : ∀ P ρ, IsSharedSystem G R p B P ρ → ∀ x,
      IsLaw (panelPred G R c L (localData k P ρ) x) ∧
        renyiDiv 1 (P x) (panelPred G R c L (localData k P ρ) x) ≤ ENNReal.ofReal (Y * n) := by
    intro P ρ hsys x
    rw [panelPred_localData x hrem keptLabels_subset hp0 hp hsys]
    obtain ⟨hlaw, hle⟩ := renyiDiv_prodPred_le_kept hp0 hp hsys L one_ne_zero x
    have hT := renyiDiv_keptPred_le_total (c := c) hp.le hBH hsys (hsys.pos hp0 (by linarith))
      L x
    refine ⟨hlaw, hle.trans ((add_le_add hT le_rfl).trans ?_)⟩
    rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hb)
      (mul_nonneg hc1 (Nat.cast_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hI]
    have h1 : capAlpha 1 p * (#(keptInterior G R c S)ᶜ : ℕ) ≤ capAlpha 1 p * (X * n) :=
      mul_le_mul_of_nonneg_left hM hc1
    have h2 : ((#L - 1 : ℕ) : ℝ) * b ≤ 2 * n / k * b := mul_le_mul_of_nonneg_right hr hb
    have e : Y * n = 2 * n / k * b + capAlpha 1 p * (X * n) := by
      rw [hY]
      ring
    rw [e]
    linarith
  have h := predRisk_le_of_predictor (k := k) (α := 1) (C := IsSharedSystem G R p B) _ hdiv
  have h' : ENNReal.ofReal (Y * n) / Fintype.card V = ENNReal.ofReal Y := by
    rw [ENNReal.ofReal_mul hYnn, hn, ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  rw [h'] at h
  unfold predSh
  exact ENNReal.toReal_le_of_le_ofReal hYnn h

end OneGraph

/-! ## The limits -/

section Limit

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj] {D : ℕ}
  {p : ℝ}

/-- The limit argument for the prediction risk under a budget allowing a constant signal. -/
theorem isLUB_predSh_of_bounds (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    {α : ℝ≥0∞} (hα : α ≠ 0) {B : ℕ → SignalBudget} (hB1 : ∀ k, B k 1 pointLaw) {b : ℕ → ℝ}
    (hbo : b =o[atTop] fun k => (k : ℝ))
    (hF : ∀ R k, 1 ≤ k → ∀ a : ℝ, 0 < a → ∀ i, predSh (G i) p (B k) R k α ≤
      capAlpha α p * (sAK (G i) a k + 2 * ((D : ℝ) + 1) ^ R * a) + 2 * b k / k) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        predSh (G i) p (B k) R k α) atTop) (capAlpha α p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        predSh (G i) p (B k) R k α) atTop) (capAlpha α p * theta G) := by
  obtain ⟨⟨l, hl, hlub⟩, -⟩ := Cap.theorem7_prediction hD hp0 hp hα
  have hanti : ∀ R, Antitone fun k => familySup fun i => predRK (G i) p R k α :=
    fun R k k' hk => familySup_le (familySup_nonneg fun i => predRK_nonneg) fun i =>
      (predRK_anti hα hk).trans (le_familySup (fun i => predRK_le_one hα) i)
  refine isLUB_limsup_of_bounds hlub (fun R k => ?_)
    (fun R k => familySup_nonneg fun i => Moment.predSh_nonneg)
    (fun R k => familySup_le zero_le_one fun i => Moment.predSh_le_one hα)
    (eventually_familySup_le (D := D) (capAlpha_nonneg hp0.le (by linarith) hα) hbo hF)
  exact ((hanti R).le_of_tendsto (hl R) k).trans (familySup_le
    (familySup_nonneg fun i => Moment.predSh_nonneg) fun i =>
      (predRK_le_predSh_of (hB1 k) hα).trans
        (le_familySup (fun i => Moment.predSh_le_one hα) i))

/-- **Theorem 1, first row, column `H_β`, orders `0 < α < 1`.** For a family of graphs of maximum
degree at most `D`, `0 < p < 1/2`, `0 < α < 1`, and the entropy budget `H_β(S) ≤ b_k` of any
order `β > 0` with `b_k ≥ 0` and `b_k = o(k)`: `sup_R limsup_k sup_G P_{α,R,k}(G) = C_α θ(𝒢)`,
and the same with `liminf`. -/
theorem theorem1_prediction_renyi_below (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {β : ℝ≥0∞} (hβ : β ≠ 0)
    {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k) (hbo : b =o[atTop] fun k => (k : ℝ)) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        predSh (G i) p (renyiBudget β (b k)) R k (ENNReal.ofReal a)) atTop)
        (capAlpha (ENNReal.ofReal a) p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        predSh (G i) p (renyiBudget β (b k)) R k (ENNReal.ofReal a)) atTop)
        (capAlpha (ENNReal.ofReal a) p * theta G) := by
  refine isLUB_predSh_of_bounds hD hp0 hp (by simpa using ha0) (fun k => renyiBudget_one (hb0 k))
    (hbo.const_mul_left ((3 + a / (1 - a)) / 2)) fun R k hk a' ha' i =>
      (predSh_le_below (hD i) hk ha'.le hβ (hb0 k) ha0 ha1 hp0 hp).trans (le_of_eq ?_)
  ring

/-- **Theorem 1, first row, order `α = 1`.** Under budgets `B k` that allow a constant signal and
force `H(S) ≤ b_k` with `b_k = o(k)`: `sup_R limsup_k sup_G P_{1,R,k}(G) = C_1 θ(𝒢)`, and the same
with `liminf`. -/
theorem theorem1_prediction_one (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    {B : ℕ → SignalBudget} {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hBH : ∀ k (N : ℕ) (w : Fin N → ℝ), IsLaw w → B k N w → shannon w ≤ b k)
    (hB1 : ∀ k, B k 1 pointLaw) (hbo : b =o[atTop] fun k => (k : ℝ)) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        predSh (G i) p (B k) R k 1) atTop) (capAlpha 1 p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        predSh (G i) p (B k) R k 1) atTop) (capAlpha 1 p * theta G) :=
  isLUB_predSh_of_bounds hD hp0 hp one_ne_zero hB1 hbo fun _ k hk _ ha i =>
    predSh_one_le_total (hD i) hk ha.le (hb0 k) (hBH k) hp0 hp

/-- **Theorem 1, first row, column `H_β, 0 < β ≤ 1`, order `α = 1`.** -/
theorem theorem1_prediction_renyi_one (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hbo : b =o[atTop] fun k => (k : ℝ)) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        predSh (G i) p (renyiBudget β (b k)) R k 1) atTop) (capAlpha 1 p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        predSh (G i) p (renyiBudget β (b k)) R k 1) atTop) (capAlpha 1 p * theta G) :=
  theorem1_prediction_one hD hp0 hp hb0
    (fun _ _ _ hw hB => shannon_le_of_renyiBudget hβ0 hβ1 hw hB)
    (fun k => renyiBudget_one (hb0 k)) hbo

end Limit

end Irrev.Share.Limit
