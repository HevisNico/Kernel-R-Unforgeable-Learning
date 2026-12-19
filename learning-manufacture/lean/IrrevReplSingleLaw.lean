import IrrevReplSingleTheorem
import IrrevReplSingleLimit

/-! # The graph law for a single reversal (eq. (15), Corollary 8 in conditional form)

Paper page 16. Take `K = P*` in Theorem 7 and the uniform prior on `T` positions. With
`s(x, y) = log₂ (π x P x y / (π y P y x))` under the forward pair `J`:

* `law15`: `Pr_J{s > log₂ T + γ} - 2^(-γ) ≤ V, A`, `V ≤ Pr_J{s > log₂ T - γ} + (1/2) 2^(-γ/2)`,
  `A ≤ Pr_J{s > log₂ T - γ} + 2^(-γ)` (no mixing assumption).
* For a sequence of positive stationary chains `(π n, P n)` and `T n = ⌈2^(r n)⌉`, with
  `σ n = E_J s / n` and the concentration interface `E_J |s - E_J s| ≤ e n * n`, `e n → 0`:
  `search_achievability` (`σ n → σ̄ > r` gives `V n, A n → 1`), `search_strong_converse`
  (`σ̄ < r` gives `V n, A n → 0`), `search_threshold` (the threshold is `σ̄`), and
  `search_converse`: without concentration, `V n → 1` or `A n → 1` forces `liminf σ n ≥ r`.

The device-class bound `σ̄ ≤ θ Γ_p` of the upstream paper is not formalized here; these
statements reduce the search rate to the limit of `σ n`.
-/

namespace Irrev.Repl.Single

open Finset Filter Topology

section OneChain

variable {Ω : Type*} [Fintype Ω]

/-- A positive finite chain started at a stationary law. -/
structure IsPosChain (π : Ω → ℝ) (P : Ω → Ω → ℝ) : Prop where
  pi_pos : ∀ x, 0 < π x
  pi_sum : ∑ x, π x = 1
  P_pos : ∀ x y, 0 < P x y
  P_sum : ∀ x, ∑ y, P x y = 1
  pi_P : ∀ y, ∑ x, π x * P x y = π y

variable {π : Ω → ℝ} {P : Ω → Ω → ℝ}

theorem IsPosChain.setting (h : IsPosChain π P) : Setting π P (revK π P) :=
  setting_revK h.pi_pos h.pi_sum h.P_pos h.P_sum h.pi_P

/-- The uniform prior on `T` positions. -/
noncomputable def wUnif (T : ℕ) : Fin T → ℝ := fun _ => 1 / T

theorem isPrior_wUnif {T : ℕ} (hT : 0 < T) : IsPrior (wUnif T) where
  nonneg _ := by simp [wUnif]
  sum_one := by
    have : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp [wUnif, this]

/-- `Pr_J{s > t}` under the forward pair. -/
noncomputable def tailS (π : Ω → ℝ) (P : Ω → Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ x, ∑ y, if t < sPair π P x y then π x * P x y else 0

/-- `E_J s`, the mean of the pair statistic (`n σ` in the paper). -/
noncomputable def meanS (π : Ω → ℝ) (P : Ω → Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, π x * P x y * sPair π P x y

/-- `E_J |s - E_J s|`. -/
noncomputable def devS (π : Ω → ℝ) (P : Ω → Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, π x * P x y * |sPair π P x y - meanS π P|

/-- Detection of one reversed step at a uniform position among `T`. -/
noncomputable def detVRev (π : Ω → ℝ) (P : Ω → Ω → ℝ) (T : ℕ) : ℝ :=
  detV π P (revK π P) T (wUnif T)

/-- Localization of one reversed step at a uniform position among `T`. -/
noncomputable def locARev (π : Ω → ℝ) (P : Ω → Ω → ℝ) (T : ℕ) : ℝ :=
  locA π P (revK π P) T (wUnif T)

theorem uTail_revK_unif (h : IsPosChain π P) {T : ℕ} (hT : 0 < T) (c : ℝ) :
    uTail π P (revK π P) T (wUnif T) c = tailS π P (Real.logb 2 T + c) := by
  rw [uTail_revK h.pi_pos]
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [wUnif, one_div, Real.logb_inv, neg_neg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [tailS, ← mul_assoc, mul_inv_cancel₀ hT', one_mul]

/-- Eq. (15) at finite size: the bounds of Theorem 7 for a reversed step at a uniform
position. -/
theorem law15 (h : IsPosChain π P) {T : ℕ} (hT : 0 < T) (γ : ℝ) :
    tailS π P (Real.logb 2 T + γ) - (2 : ℝ) ^ (-γ) ≤ detVRev π P T ∧
      detVRev π P T ≤ tailS π P (Real.logb 2 T - γ) + (1 / 2) * (2 : ℝ) ^ (-γ / 2) ∧
      tailS π P (Real.logb 2 T + γ) - (2 : ℝ) ^ (-γ) ≤ locARev π P T ∧
      locARev π P T ≤ tailS π P (Real.logb 2 T - γ) + (2 : ℝ) ^ (-γ) := by
  have h7 := theorem7 h.setting (isPrior_wUnif hT) γ
  rw [uTail_revK_unif h hT, uTail_revK_unif h hT, ← sub_eq_add_neg] at h7
  exact h7

theorem detV_nonneg {K : Ω → Ω → ℝ} {T : ℕ} (w : Fin T → ℝ) : 0 ≤ detV π P K T w :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem detV_le_one {K : Ω → Ω → ℝ} {T : ℕ} {w : Fin T → ℝ} (hS : Setting π P K)
    (hw : IsPrior w) : detV π P K T w ≤ 1 := by
  rw [detV, tvDist_eq_sum_max _ _ (by rw [sum_lawF hS, sum_lawMix hS hw]),
    ← sum_lawMix hS hw]
  refine Finset.sum_le_sum (fun ω _ => max_le ?_ (lawMix_nonneg hS hw ω))
  linarith [lawF_nonneg hS ω]

theorem locSucc_le_one {K : Ω → Ω → ℝ} {T : ℕ} {w : Fin T → ℝ} (hS : Setting π P K)
    (hw : IsPrior w) (J : (Fin (T + 1) → Ω) → Fin T) : locSucc π P K T w J ≤ 1 := by
  rw [locSucc_eq, ← sum_lawMix hS hw]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  exact Finset.single_le_sum (f := fun j => w j * lawQ π P K T j ω)
    (fun j _ => mul_nonneg (hw.nonneg j) (lawQ_nonneg hS j ω)) (Finset.mem_univ (J ω))

theorem locA_le_one {K : Ω → Ω → ℝ} {T : ℕ} {w : Fin T → ℝ} (hS : Setting π P K)
    (hw : IsPrior w) : locA π P K T w ≤ 1 := by
  have := nonempty_of_prior hw
  exact ciSup_le (fun J => locSucc_le_one hS hw J)

theorem locA_nonneg {K : Ω → Ω → ℝ} {T : ℕ} {w : Fin T → ℝ} (hS : Setting π P K)
    (hw : IsPrior w) : 0 ≤ locA π P K T w := by
  have := nonempty_of_prior hw
  obtain ⟨j⟩ := this
  refine le_trans ?_ (locSucc_le_locA (fun _ => j))
  rw [locSucc_eq]
  exact Finset.sum_nonneg (fun ω _ => mul_nonneg (hw.nonneg j) (lawQ_nonneg hS j ω))

theorem tailS_anti (π : Ω → ℝ) (P : Ω → Ω → ℝ) (hπP : ∀ x y, 0 ≤ π x * P x y) :
    Antitone (tailS π P) := by
  intro t t' htt'
  refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt htt' h1) h2
  · exact hπP x y
  · exact le_rfl

theorem sum_pair (h : IsPosChain π P) : ∑ x, ∑ y, π x * P x y = 1 := by
  simp only [← Finset.mul_sum, h.P_sum, mul_one]
  exact h.pi_sum

/-- Markov's inequality below the mean. -/
theorem one_sub_tailS_le (h : IsPosChain π P) {t d : ℝ} (hd : 0 < d)
    (ht : t ≤ meanS π P - d) : 1 - tailS π P t ≤ devS π P / d := by
  rw [← sum_pair h, tailS, devS, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_le_sum (fun y _ => ?_)
  have hJ := mul_pos (h.pi_pos x) (h.P_pos x y)
  split_ifs with h1
  · rw [sub_self]
    exact div_nonneg (mul_nonneg hJ.le (abs_nonneg _)) hd.le
  · rw [sub_zero, le_div_iff₀ hd]
    have : d ≤ |sPair π P x y - meanS π P| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith [not_lt.mp h1]) (le_abs_self _)
    exact mul_le_mul_of_nonneg_left this hJ.le

/-- Markov's inequality above the mean. -/
theorem tailS_le (h : IsPosChain π P) {t d : ℝ} (hd : 0 < d) (ht : meanS π P + d ≤ t) :
    tailS π P t ≤ devS π P / d := by
  rw [tailS, devS, Finset.sum_div]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum (fun y _ => ?_)
  have hJ := mul_pos (h.pi_pos x) (h.P_pos x y)
  split_ifs with h1
  · rw [le_div_iff₀ hd]
    have : d ≤ |sPair π P x y - meanS π P| :=
      le_trans (by linarith) (le_abs_self _)
    exact mul_le_mul_of_nonneg_left this hJ.le
  · exact div_nonneg (mul_nonneg hJ.le (abs_nonneg _)) hd.le

theorem mul_log_two_lt_two_rpow (u : ℝ) : u * Real.log 2 < (2 : ℝ) ^ u := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  linarith [Real.add_one_le_exp (Real.log 2 * u)]

/-- The mean bound: `t Pr_J{s > t} - 1 / ln 2 ≤ E_J s` for every `t` (from `E_J 2^(-s) = 1`,
which gives `E_J (-s)₊ ≤ 1 / ln 2`). -/
theorem mean_ge (h : IsPosChain π P) (t : ℝ) :
    t * tailS π P t - 1 / Real.log 2 ≤ meanS π P := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := sum_two_rpow_neg_sPair h.pi_pos h.pi_sum h.P_pos h.P_sum
  have e : 1 / Real.log 2 =
      ∑ x, ∑ y, π x * P x y * ((2 : ℝ) ^ (-sPair π P x y) / Real.log 2) := by
    simp only [← mul_div_assoc, ← Finset.sum_div, h2]
  rw [e, tailS, meanS, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun y _ => ?_)
  have hJ := mul_pos (h.pi_pos x) (h.P_pos x y)
  have hpos : 0 ≤ (2 : ℝ) ^ (-sPair π P x y) / Real.log 2 :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) hlog.le
  have hneg : -sPair π P x y ≤ (2 : ℝ) ^ (-sPair π P x y) / Real.log 2 := by
    rw [le_div_iff₀ hlog]
    exact (mul_log_two_lt_two_rpow _).le
  split_ifs with h1
  · have : t * (π x * P x y) - π x * P x y * ((2 : ℝ) ^ (-sPair π P x y) / Real.log 2) ≤
        π x * P x y * t := by nlinarith
    nlinarith
  · nlinarith

end OneChain

section Sequence

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
variable (π : ∀ n, Ω n → ℝ) (P : ∀ n, Ω n → Ω n → ℝ) (r : ℝ)

/-- The number of positions `T n = ⌈2 ^ (r n)⌉`. -/
noncomputable def horizon (r : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ (r * n)⌉₊

theorem horizon_pos (n : ℕ) : 0 < horizon r n :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by norm_num) _)

theorem logb_horizon_ge (n : ℕ) : r * n ≤ Real.logb 2 (horizon r n) := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) (r * n)) (Nat.le_ceil ((2 : ℝ) ^ (r * n)))
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h

theorem logb_horizon_le (hr : 0 ≤ r) (n : ℕ) : Real.logb 2 (horizon r n) ≤ r * n + 1 := by
  have hpos : (0 : ℝ) < horizon r n := by exact_mod_cast horizon_pos r n
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r * n) := Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : (horizon r n : ℝ) ≤ 2 * (2 : ℝ) ^ (r * n) := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (r * n))
    unfold horizon
    linarith
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos h2
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num)] at h3
  linarith

/-- Detection `V n` for `T n = ⌈2 ^ (r n)⌉` uniform positions. -/
noncomputable def searchV (n : ℕ) : ℝ := detVRev (π n) (P n) (horizon r n)

/-- Localization `A n` for `T n = ⌈2 ^ (r n)⌉` uniform positions. -/
noncomputable def searchA (n : ℕ) : ℝ := locARev (π n) (P n) (horizon r n)

/-- `σ n = E_J s / n`. -/
noncomputable def sigmaSeq (n : ℕ) : ℝ := meanS (π n) (P n) / n

variable {π P r}

theorem tailLaw_seq (hC : ∀ n, IsPosChain (π n) (P n)) :
    TailLaw (fun n => tailS (π n) (P n)) (fun n => meanS (π n) (P n))
      (fun n => devS (π n) (P n)) where
  below n _ _ hd ht := one_sub_tailS_le (hC n) hd ht
  above n _ _ hd ht := tailS_le (hC n) hd ht
  mean n t := mean_ge (hC n) t

theorem tailBounds_V (hC : ∀ n, IsPosChain (π n) (P n)) (hr : 0 ≤ r) :
    TailBounds r (searchV π P r) (fun n => tailS (π n) (P n))
      (fun n => Real.logb 2 (horizon r n)) where
  nonneg n := detV_nonneg _
  le_one n := detV_le_one (hC n).setting (isPrior_wUnif (horizon_pos r n))
  lower n γ _ := (law15 (hC n) (horizon_pos r n) γ).1
  upper n γ _ := by
    have h := (law15 (hC n) (horizon_pos r n) γ).2.1
    have : 0 ≤ (2 : ℝ) ^ (-γ / 2) := Real.rpow_nonneg (by norm_num) _
    simp only [searchV]
    linarith
  L_ge n := logb_horizon_ge r n
  L_le n := logb_horizon_le r hr n
  anti n := tailS_anti _ _ (fun x y => (mul_pos ((hC n).pi_pos x) ((hC n).P_pos x y)).le)

theorem tailBounds_A (hC : ∀ n, IsPosChain (π n) (P n)) (hr : 0 ≤ r) :
    TailBounds r (searchA π P r) (fun n => tailS (π n) (P n))
      (fun n => Real.logb 2 (horizon r n)) where
  nonneg n := locA_nonneg (hC n).setting (isPrior_wUnif (horizon_pos r n))
  le_one n := locA_le_one (hC n).setting (isPrior_wUnif (horizon_pos r n))
  lower n γ _ := (law15 (hC n) (horizon_pos r n) γ).2.2.1
  upper n γ hγ := by
    have h := (law15 (hC n) (horizon_pos r n) γ).2.2.2
    have : (2 : ℝ) ^ (-γ) ≤ (2 : ℝ) ^ (-γ / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simp only [searchA]
    linarith
  L_ge n := logb_horizon_ge r n
  L_le n := logb_horizon_le r hr n
  anti n := tailS_anti _ _ (fun x y => (mul_pos ((hC n).pi_pos x) ((hC n).P_pos x y)).le)

/-- Achievability (Corollary 8, lower half, conditional on concentration). -/
theorem search_achievability (hC : ∀ n, IsPosChain (π n) (P n)) (hr : 0 < r) {σ : ℝ}
    (hσ : Tendsto (sigmaSeq π P) atTop (𝓝 σ)) (hrσ : r < σ) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hD : ∀ n, devS (π n) (P n) ≤ e n * n) :
    Tendsto (searchV π P r) atTop (𝓝 1) ∧ Tendsto (searchA π P r) atTop (𝓝 1) :=
  ⟨tendsto_one_of_lt (tailBounds_V hC hr.le) (tailLaw_seq hC) hσ hrσ he hD,
    tendsto_one_of_lt (tailBounds_A hC hr.le) (tailLaw_seq hC) hσ hrσ he hD⟩

/-- Strong converse under concentration: above the rate both criteria tend to zero. -/
theorem search_strong_converse (hC : ∀ n, IsPosChain (π n) (P n)) (hr : 0 < r) {σ : ℝ}
    (hσ : Tendsto (sigmaSeq π P) atTop (𝓝 σ)) (hσr : σ < r) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hD : ∀ n, devS (π n) (P n) ≤ e n * n) :
    Tendsto (searchV π P r) atTop (𝓝 0) ∧ Tendsto (searchA π P r) atTop (𝓝 0) :=
  ⟨tendsto_zero_of_gt (tailBounds_V hC hr.le) (tailLaw_seq hC) hσ hσr he hD,
    tendsto_zero_of_gt (tailBounds_A hC hr.le) (tailLaw_seq hC) hσ hσr he hD⟩

/-- Converse without concentration: if `V n → 1` or `A n → 1`, then `liminf σ n ≥ r`. -/
theorem search_converse (hC : ∀ n, IsPosChain (π n) (P n)) (hr : 0 < r)
    (h : Tendsto (searchV π P r) atTop (𝓝 1) ∨ Tendsto (searchA π P r) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, r - ε ≤ sigmaSeq π P n := by
  rcases h with h | h
  · exact eventually_ge_of_tendsto_one (tailBounds_V hC hr.le) (tailLaw_seq hC) hr h hε
  · exact eventually_ge_of_tendsto_one (tailBounds_A hC hr.le) (tailLaw_seq hC) hr h hε

/-- The search rate is the limit of `σ n`: under concentration, for `r > 0`, `r ≠ σ̄`,
`V n → 1` if and only if `r < σ̄`, and likewise for `A n`. -/
theorem search_threshold (hC : ∀ n, IsPosChain (π n) (P n)) (hr : 0 < r) {σ : ℝ}
    (hσ : Tendsto (sigmaSeq π P) atTop (𝓝 σ)) (hne : r ≠ σ) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hD : ∀ n, devS (π n) (P n) ≤ e n * n) :
    (Tendsto (searchV π P r) atTop (𝓝 1) ↔ r < σ) ∧
      (Tendsto (searchA π P r) atTop (𝓝 1) ↔ r < σ) := by
  refine ⟨⟨fun h1 => ?_, fun hlt => (search_achievability hC hr hσ hlt he hD).1⟩,
    ⟨fun h1 => ?_, fun hlt => (search_achievability hC hr hσ hlt he hD).2⟩⟩
  · by_contra hn
    have hgt : σ < r := lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hne)
    have h0 := (search_strong_converse hC hr hσ hgt he hD).1
    exact one_ne_zero (tendsto_nhds_unique h1 h0)
  · by_contra hn
    have hgt : σ < r := lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hne)
    have h0 := (search_strong_converse hC hr hσ hgt he hD).2
    exact one_ne_zero (tendsto_nhds_unique h1 h0)

end Sequence

end Irrev.Repl.Single
