import IrrevReplSingleLaw

/-! # Eq. (15) for an arbitrary prior, with explicit error terms

Paper page 16: "(15) ... works for arbitrary `T` and priors varying with `n`". For `K = P*`, any
prior `w` on `T` positions and `H j = -log₂ w j`, with `m = E_J s` and `D = E_J |s - m|`, for all
`γ` and `d > 0` (`law15_prior`):

  `Pr_w{H + γ ≤ m - d} - D / d - 2^(-γ) ≤ V, A`,
  `V ≤ Pr_w{H - γ < m + d} + D / d + (1/2) 2^(-γ/2)`,  `A ≤ Pr_w{H - γ < m + d} + D / d + 2^(-γ)`.

With `m = n σ`, `d = γ = n δ / 2` and `D ≤ e n * n` this is (15) with the `o(1)` terms
`2 e / δ + 2^(-n δ / 2)` (resp. `2^(-n δ / 4)`).

The example of the paper (`search_beta`): put mass `β` on the first step and spread `1 - β`
uniformly over `⌈2^(r n)⌉` other steps. If `σ n → σ̄` with `0 < σ̄ < r` and `s` concentrates,
then both `V n` and `A n` tend to `β`.
-/

namespace Irrev.Repl.Single

open Finset Filter Topology

section OneChain

variable {Ω : Type*} [Fintype Ω] {π : Ω → ℝ} {P : Ω → Ω → ℝ} {T : ℕ} {w : Fin T → ℝ}

/-- `Pr_w{H_w ∈ S}` for the prior `w`, written as a sum over positions with a condition. -/
noncomputable def priorMass (w : Fin T → ℝ) (c : ℝ → Prop) [DecidablePred c] : ℝ :=
  ∑ j, if c (-Real.logb 2 (w j)) then w j else 0

theorem uTail_revK_eq (h : IsPosChain π P) (c : ℝ) :
    uTail π P (revK π P) T w c = ∑ j, w j * tailS π P (-Real.logb 2 (w j) + c) := by
  rw [uTail_revK h.pi_pos]
  rfl

theorem tailS_le_one (h : IsPosChain π P) (t : ℝ) : tailS π P t ≤ 1 := by
  rw [← sum_pair h, tailS]
  refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
  split_ifs
  · exact le_rfl
  · exact (mul_pos (h.pi_pos x) (h.P_pos x y)).le

theorem tailS_nonneg (h : IsPosChain π P) (t : ℝ) : 0 ≤ tailS π P t := by
  refine Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => ?_))
  split_ifs
  · exact (mul_pos (h.pi_pos x) (h.P_pos x y)).le
  · exact le_rfl

theorem devS_nonneg (h : IsPosChain π P) : 0 ≤ devS π P :=
  Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ =>
    mul_nonneg (mul_pos (h.pi_pos x) (h.P_pos x y)).le (abs_nonneg _)))

theorem uTail_revK_ge (h : IsPosChain π P) (hw : IsPrior w) (γ : ℝ) {d : ℝ} (hd : 0 < d) :
    priorMass w (fun H => H + γ ≤ meanS π P - d) - devS π P / d ≤
      uTail π P (revK π P) T w γ := by
  rw [uTail_revK_eq h, priorMass]
  have hDd : 0 ≤ devS π P / d := div_nonneg (devS_nonneg h) hd.le
  calc (∑ j, if -Real.logb 2 (w j) + γ ≤ meanS π P - d then w j else 0) - devS π P / d
      = ∑ j, ((if -Real.logb 2 (w j) + γ ≤ meanS π P - d then w j else 0) -
          w j * (devS π P / d)) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_one, one_mul]
    _ ≤ ∑ j, w j * tailS π P (-Real.logb 2 (w j) + γ) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hwj := hw.nonneg j
        split_ifs with hc
        · have := one_sub_tailS_le h hd hc
          nlinarith
        · nlinarith [tailS_nonneg h (-Real.logb 2 (w j) + γ)]

theorem uTail_revK_le (h : IsPosChain π P) (hw : IsPrior w) (γ : ℝ) {d : ℝ} (hd : 0 < d) :
    uTail π P (revK π P) T w (-γ) ≤
      priorMass w (fun H => H - γ < meanS π P + d) + devS π P / d := by
  rw [uTail_revK_eq h, priorMass]
  calc ∑ j, w j * tailS π P (-Real.logb 2 (w j) + -γ)
      ≤ ∑ j, ((if -Real.logb 2 (w j) - γ < meanS π P + d then w j else 0) +
          w j * (devS π P / d)) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hwj := hw.nonneg j
        have hDd : 0 ≤ devS π P / d := div_nonneg (devS_nonneg h) hd.le
        rw [← sub_eq_add_neg]
        split_ifs with hc
        · nlinarith [tailS_le_one h (-Real.logb 2 (w j) - γ)]
        · have := tailS_le h hd (not_lt.mp hc)
          nlinarith
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.sum_one, one_mul]

/-- Eq. (15) at finite size for an arbitrary prior. -/
theorem law15_prior (h : IsPosChain π P) (hw : IsPrior w) (γ : ℝ) {d : ℝ} (hd : 0 < d) :
    priorMass w (fun H => H + γ ≤ meanS π P - d) - devS π P / d - (2 : ℝ) ^ (-γ) ≤
        detV π P (revK π P) T w ∧
      detV π P (revK π P) T w ≤ priorMass w (fun H => H - γ < meanS π P + d) +
        devS π P / d + (1 / 2) * (2 : ℝ) ^ (-γ / 2) ∧
      priorMass w (fun H => H + γ ≤ meanS π P - d) - devS π P / d - (2 : ℝ) ^ (-γ) ≤
        locA π P (revK π P) T w ∧
      locA π P (revK π P) T w ≤ priorMass w (fun H => H - γ < meanS π P + d) +
        devS π P / d + (2 : ℝ) ^ (-γ) := by
  have h7 := theorem7 h.setting hw γ
  have hl := uTail_revK_ge h hw γ hd
  have hu := uTail_revK_le h hw γ hd
  refine ⟨by linarith [h7.1], by linarith [h7.2.1], by linarith [h7.2.2.1],
    by linarith [h7.2.2.2]⟩

end OneChain

/-- Mass `β` on the first of `N + 1` steps, `(1 - β) / N` on each other step. -/
noncomputable def wBeta (β : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun j => if j = 0 then β else (1 - β) / N

theorem isPrior_wBeta {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {N : ℕ} (hN : 0 < N) :
    IsPrior (wBeta β N) where
  nonneg j := by
    unfold wBeta
    split_ifs
    · exact hβ0
    · exact div_nonneg (by linarith) (Nat.cast_nonneg N)
  sum_one := by
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Fin.sum_univ_succ]
    simp only [wBeta, ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

section Sequence

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
variable {π : ∀ n, Ω n → ℝ} {P : ∀ n, Ω n → Ω n → ℝ} {r : ℝ}

/-- The paper's example after (15): with mass `β` on the first step and the rest spread over
`⌈2^(r n)⌉` steps, both criteria converge to `β` when `0 < σ̄ < r` (under concentration). -/
theorem search_beta (hC : ∀ n, IsPosChain (π n) (P n)) {σ : ℝ}
    (hσ : Tendsto (sigmaSeq π P) atTop (𝓝 σ)) (hσ0 : 0 < σ) (hσr : σ < r) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hD : ∀ n, devS (π n) (P n) ≤ e n * n) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n => detV (π n) (P n) (revK (π n) (P n)) (horizon r n + 1)
        (wBeta β (horizon r n))) atTop (𝓝 β) ∧
      Tendsto (fun n => locA (π n) (P n) (revK (π n) (P n)) (horizon r n + 1)
        (wBeta β (horizon r n))) atTop (𝓝 β) := by
  set δ := min σ (r - σ) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact div_pos (lt_min hσ0 (by linarith)) (by norm_num)
  have hδσ : 4 * δ ≤ σ := by rw [hδdef]; linarith [min_le_left σ (r - σ)]
  have hδr : σ + 4 * δ ≤ r := by rw [hδdef]; linarith [min_le_right σ (r - σ)]
  have hlo : ∀ᶠ n : ℕ in atTop, σ - δ < sigmaSeq π P n :=
    (tendsto_order.1 hσ).1 _ (by linarith)
  have hhi : ∀ᶠ n : ℕ in atTop, sigmaSeq π P n < σ + δ :=
    (tendsto_order.1 hσ).2 _ (by linarith)
  have hbig : ∀ᶠ n : ℕ in atTop, -Real.logb 2 β ≤ (n : ℝ) * δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (-Real.logb 2 β / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have key : ∀ᶠ n : ℕ in atTop,
      β - e n / δ - (2 : ℝ) ^ (-((n : ℝ) * δ)) ≤ detV (π n) (P n) (revK (π n) (P n))
          (horizon r n + 1) (wBeta β (horizon r n)) ∧
        detV (π n) (P n) (revK (π n) (P n)) (horizon r n + 1) (wBeta β (horizon r n)) ≤
          β + e n / δ + (2 : ℝ) ^ (-((n : ℝ) * (δ / 2))) ∧
        β - e n / δ - (2 : ℝ) ^ (-((n : ℝ) * δ)) ≤ locA (π n) (P n) (revK (π n) (P n))
          (horizon r n + 1) (wBeta β (horizon r n)) ∧
        locA (π n) (P n) (revK (π n) (P n)) (horizon r n + 1) (wBeta β (horizon r n)) ≤
          β + e n / δ + (2 : ℝ) ^ (-((n : ℝ) * δ)) := by
    filter_upwards [hlo, hhi, hbig, eventually_gt_atTop 0] with n h1 h2 h3 hn0
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnd : 0 < (n : ℝ) * δ := mul_pos hn hδ
    have hm1 : (n : ℝ) * (σ - δ) ≤ meanS (π n) (P n) := by
      simp only [sigmaSeq] at h1
      rw [lt_div_iff₀ hn] at h1
      linarith
    have hm2 : meanS (π n) (P n) ≤ (n : ℝ) * (σ + δ) := by
      simp only [sigmaSeq] at h2
      rw [div_lt_iff₀ hn] at h2
      linarith
    have hNpos := horizon_pos r n
    have hw := isPrior_wBeta hβ0.le hβ1.le hNpos
    have L := law15_prior (hC n) hw ((n : ℝ) * δ) hnd
    have hDe := div_le_of_dev hD hδ hn
    have hpl : β ≤ priorMass (wBeta β (horizon r n))
        (fun H => H + n * δ ≤ meanS (π n) (P n) - n * δ) := by
      rw [priorMass, Fin.sum_univ_succ]
      have hc : -Real.logb 2 (wBeta β (horizon r n) 0) + n * δ ≤
          meanS (π n) (P n) - n * δ := by
        simp only [wBeta, ite_true]
        nlinarith
      rw [ite_eq_left hc]
      have hrest : 0 ≤ ∑ i : Fin (horizon r n), (if -Real.logb 2 (wBeta β (horizon r n) i.succ) +
          n * δ ≤ meanS (π n) (P n) - n * δ then wBeta β (horizon r n) i.succ else 0) :=
        Finset.sum_nonneg (fun i _ => by
          split_ifs
          · exact hw.nonneg _
          · exact le_rfl)
      simp only [wBeta, ite_true] at hrest ⊢
      linarith
    have hpu : priorMass (wBeta β (horizon r n))
        (fun H => H - n * δ < meanS (π n) (P n) + n * δ) ≤ β := by
      rw [priorMass, Fin.sum_univ_succ]
      have hN' : (horizon r n : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
      have hrest : ∀ i : Fin (horizon r n), ¬ (-Real.logb 2 (wBeta β (horizon r n) i.succ) -
          n * δ < meanS (π n) (P n) + n * δ) := by
        intro i
        rw [not_lt]
        simp only [wBeta, Fin.succ_ne_zero, ite_false]
        rw [Real.logb_div (by linarith) hN']
        have hlb := logb_horizon_ge r n
        have h1β := Real.logb_nonpos (b := 2) (by norm_num) (by linarith) (by linarith : 1 - β ≤ 1)
        nlinarith
      simp only [hrest, ite_false, Finset.sum_const_zero, add_zero]
      split_ifs
      · simp [wBeta]
      · exact hβ0.le
    have h2a : (2 : ℝ) ^ (-((n : ℝ) * δ) / 2) = (2 : ℝ) ^ (-((n : ℝ) * (δ / 2))) :=
      two_rpow_half n δ
    have h2b : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) * (δ / 2))) := Real.rpow_nonneg (by norm_num) _
    rw [h2a] at L
    refine ⟨by linarith [L.1], by linarith [L.2.1], by linarith [L.2.2.1], by linarith [L.2.2.2]⟩
  have hlim1 : Tendsto (fun n : ℕ => β - e n / δ - (2 : ℝ) ^ (-((n : ℝ) * δ))) atTop (𝓝 β) := by
    have := ((tendsto_const_nhds (x := β)).sub (he.div_const δ)).sub (tendsto_two_rpow_neg_mul hδ)
    simpa using this
  have hlim2 : Tendsto (fun n : ℕ => β + e n / δ + (2 : ℝ) ^ (-((n : ℝ) * (δ / 2))))
      atTop (𝓝 β) := by
    have := ((tendsto_const_nhds (x := β)).add (he.div_const δ)).add
      (tendsto_two_rpow_neg_mul (half_pos hδ))
    simpa using this
  have hlim3 : Tendsto (fun n : ℕ => β + e n / δ + (2 : ℝ) ^ (-((n : ℝ) * δ))) atTop (𝓝 β) := by
    have := ((tendsto_const_nhds (x := β)).add (he.div_const δ)).add (tendsto_two_rpow_neg_mul hδ)
    simpa using this
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 hlim2 (key.mono fun _ h => h.1)
      (key.mono fun _ h => h.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 hlim3 (key.mono fun _ h => h.2.2.1)
      (key.mono fun _ h => h.2.2.2)⟩

end Sequence

end Irrev.Repl.Single
