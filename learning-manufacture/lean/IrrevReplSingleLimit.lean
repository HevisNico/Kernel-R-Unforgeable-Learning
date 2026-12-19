import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The search law as a statement about real sequences

Paper page 16, eq. (15) and the proof of Corollary 8, separated from the chains. At scale `n`,
`B n` is a criterion (detection `V` or localization `A`), `p n t = Pr_J{s > t}` the tail of the
pair statistic, `m n = E_J s`, `D n = E_J |s - E_J s|` and `L n = log₂ T n` with
`T n = ⌈2 ^ (r n)⌉`.

* `TailBounds`: the finite inequalities of Theorem 7 for a uniform prior (`B` between
  `p (L + γ) - 2^(-γ)` and `p (L - γ) + 2^(-γ/2)`), with `r n ≤ L n ≤ r n + 1`.
* `TailLaw`: Markov's inequality for `|s - m|` and the mean bound `t p t - 1 / ln 2 ≤ m`, which
  follows from `E_J 2^(-s) = 1`.
* `tendsto_one_of_lt` (achievability) and `tendsto_zero_of_gt` (strong converse) under the
  concentration interface `D n ≤ e n * n`, `e n → 0`; `eventually_ge_of_tendsto_one` (converse
  without concentration): if `B n → 1` then `liminf m n / n ≥ r`.
-/

namespace Irrev.Repl.Single

open Filter Topology

/-- The finite bounds of Theorem 7 for the criterion `B` at every scale. -/
structure TailBounds (r : ℝ) (B : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (L : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ B n
  le_one : ∀ n, B n ≤ 1
  lower : ∀ n γ, 0 ≤ γ → p n (L n + γ) - (2 : ℝ) ^ (-γ) ≤ B n
  upper : ∀ n γ, 0 ≤ γ → B n ≤ p n (L n - γ) + (2 : ℝ) ^ (-γ / 2)
  L_ge : ∀ n, r * n ≤ L n
  L_le : ∀ n, L n ≤ r * n + 1
  anti : ∀ n, Antitone (p n)

/-- Markov bounds for the deviation of `s` and the mean bound from `E_J 2^(-s) = 1`. -/
structure TailLaw (p : ℕ → ℝ → ℝ) (m D : ℕ → ℝ) : Prop where
  below : ∀ n t d, 0 < d → t ≤ m n - d → 1 - p n t ≤ D n / d
  above : ∀ n t d, 0 < d → m n + d ≤ t → p n t ≤ D n / d
  mean : ∀ n t, t * p n t - 1 / Real.log 2 ≤ m n

theorem tendsto_two_rpow_neg_mul {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) * δ))) atTop (𝓝 0) := by
  have h : ∀ n : ℕ, (2 : ℝ) ^ (-((n : ℝ) * δ)) = ((2 : ℝ) ^ (-δ)) ^ n := by
    intro n
    rw [← Real.rpow_mul_natCast (by norm_num)]
    ring_nf
  simp only [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem two_rpow_half (n : ℕ) (δ : ℝ) :
    (2 : ℝ) ^ (-((n : ℝ) * δ) / 2) = (2 : ℝ) ^ (-((n : ℝ) * (δ / 2))) := by
  congr 1
  ring

theorem eventually_one_le_mul {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hδ] at hN
  nlinarith

variable {r : ℝ} {B : ℕ → ℝ} {p : ℕ → ℝ → ℝ} {L m D : ℕ → ℝ}

theorem div_le_of_dev {e : ℕ → ℝ} (hD : ∀ n, D n ≤ e n * n) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : (0 : ℝ) < n) : D n / ((n : ℝ) * δ) ≤ e n / δ := by
  rw [div_le_div_iff₀ (mul_pos hn hδ) hδ]
  calc D n * δ ≤ e n * n * δ := mul_le_mul_of_nonneg_right (hD n) hδ.le
    _ = e n * (n * δ) := by ring

/-- Achievability: if `m n / n → σ > r` and `s` concentrates, then `B n → 1`. -/
theorem tendsto_one_of_lt (hB : TailBounds r B p L) (hs : TailLaw p m D) {σ : ℝ}
    (hσ : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 σ)) (hrσ : r < σ) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hD : ∀ n, D n ≤ e n * n) : Tendsto B atTop (𝓝 1) := by
  set δ := (σ - r) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have h1 : ∀ᶠ n : ℕ in atTop, r + 3 * δ < m n / n :=
    (tendsto_order.1 hσ).1 _ (by rw [hδdef]; linarith)
  have hlow : ∀ᶠ n : ℕ in atTop, 1 - e n / δ - (2 : ℝ) ^ (-((n : ℝ) * δ)) ≤ B n := by
    filter_upwards [h1, eventually_one_le_mul hδ, eventually_gt_atTop 0] with n hn1 hn2 hn0
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have hm : (n : ℝ) * (r + 3 * δ) ≤ m n := by
      rw [lt_div_iff₀ hn] at hn1
      linarith
    have hnd : 0 < (n : ℝ) * δ := mul_pos hn hδ
    have ht : L n + n * δ ≤ m n - n * δ := by
      have := hB.L_le n
      nlinarith
    have hb := hs.below n _ _ hnd ht
    have hl := hB.lower n ((n : ℝ) * δ) hnd.le
    have hDe := div_le_of_dev hD hδ hn
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds hlow
    (Eventually.of_forall hB.le_one)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (he.div_const δ)).sub
    (tendsto_two_rpow_neg_mul hδ)
  simpa using this

/-- Strong converse: if `m n / n → σ < r` and `s` concentrates, then `B n → 0`. -/
theorem tendsto_zero_of_gt (hB : TailBounds r B p L) (hs : TailLaw p m D) {σ : ℝ}
    (hσ : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 σ)) (hσr : σ < r) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hD : ∀ n, D n ≤ e n * n) : Tendsto B atTop (𝓝 0) := by
  set δ := (r - σ) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have h1 : ∀ᶠ n : ℕ in atTop, m n / n < r - 3 * δ :=
    (tendsto_order.1 hσ).2 _ (by rw [hδdef]; linarith)
  have hup : ∀ᶠ n : ℕ in atTop, B n ≤ e n / δ + (2 : ℝ) ^ (-((n : ℝ) * (δ / 2))) := by
    filter_upwards [h1, eventually_gt_atTop 0] with n hn1 hn0
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have hm : m n ≤ (n : ℝ) * (r - 3 * δ) := by
      rw [div_lt_iff₀ hn] at hn1
      linarith
    have hnd : 0 < (n : ℝ) * δ := mul_pos hn hδ
    have ht : m n + n * δ ≤ L n - n * δ := by
      have := hB.L_ge n
      nlinarith
    have hb := hs.above n _ _ hnd ht
    have hu := hB.upper n ((n : ℝ) * δ) hnd.le
    rw [two_rpow_half] at hu
    have hDe := div_le_of_dev hD hδ hn
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall hB.nonneg) hup
  have := (he.div_const δ).add (tendsto_two_rpow_neg_mul (half_pos hδ))
  simpa using this

/-- Converse without concentration: if `B n → 1` then `liminf m n / n ≥ r`. -/
theorem eventually_ge_of_tendsto_one (hB : TailBounds r B p L) (hs : TailLaw p m D)
    (hr : 0 < r) (h1 : Tendsto B atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, r - ε ≤ m n / n := by
  set δ := min ε r / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; exact half_pos (lt_min hε hr)
  have hδr : δ < r := by
    rw [hδdef]
    linarith [min_le_right ε r]
  have hδε : 2 * δ ≤ ε := by
    rw [hδdef]
    linarith [min_le_left ε r]
  set c := 1 / Real.log 2 with hc
  have hg : Tendsto (fun n : ℕ => (r - δ) * (B n - (2 : ℝ) ^ (-((n : ℝ) * (δ / 2)))) - c / n)
      atTop (𝓝 (r - δ)) := by
    have := ((h1.sub (tendsto_two_rpow_neg_mul (half_pos hδ))).const_mul (r - δ)).sub
      (tendsto_const_div_atTop_nhds_zero_nat c)
    simpa using this
  have hev := (tendsto_order.1 hg).1 (r - 2 * δ) (by linarith)
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hu := hB.upper n ((n : ℝ) * δ) (mul_pos hn' hδ).le
  rw [two_rpow_half] at hu
  have hmono : p n (L n - n * δ) ≤ p n (n * (r - δ)) := by
    refine hB.anti n ?_
    have := hB.L_ge n
    nlinarith
  have hmean := hs.mean n ((n : ℝ) * (r - δ))
  have hX : (r - δ) * (B n - (2 : ℝ) ^ (-((n : ℝ) * (δ / 2)))) ≤
      (r - δ) * p n (n * (r - δ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcn : c / n * n = c := div_mul_cancel₀ c hn'.ne'
  have hmul := mul_lt_mul_of_pos_right hn hn'
  have e : ((r - δ) * (B n - (2 : ℝ) ^ (-((n : ℝ) * (δ / 2)))) - c / n) * n =
      (r - δ) * (B n - (2 : ℝ) ^ (-((n : ℝ) * (δ / 2)))) * n - c := by
    calc _ = (r - δ) * (B n - (2 : ℝ) ^ (-((n : ℝ) * (δ / 2)))) * n - c / n * n := by ring
      _ = _ := by rw [hcn]
  rw [e] at hmul
  have hX' := mul_le_mul_of_nonneg_right hX hn'.le
  rw [le_div_iff₀ hn']
  have hε' : (r - ε) * n ≤ (r - 2 * δ) * n := mul_le_mul_of_nonneg_right (by linarith) hn'.le
  nlinarith

end Irrev.Repl.Single
