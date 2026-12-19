import IrrevReplSingleVar

/-! # Theorem 7 (one changed transition), eq. (14)

Paper "What does the graph decide?", page 15. For a positive kernel `P` with stationary law `π`,
a stochastic kernel `K` preserving `π`, `T` steps and a prior `w` on the changed step,
for every real `γ` (`theorem7`):

  `u₊ - 2^(-γ) ≤ V ≤ u₋ + (1/2) 2^(-γ/2)`,   `u₊ - 2^(-γ) ≤ A ≤ u₋ + 2^(-γ)`,

with `u± = uTail (± γ) = Pr{Z > H_w ± γ}`. `A = locA` is the supremum over deterministic
estimators; randomized estimators do not do better (`locSuccRand_le_locA`).

For `K = P*` (`revK`, the stationary reversed kernel), `Z` under `π x K x y` has the law of
`s(X, Y) = log₂ (π X P X Y / (π Y P Y X))` under the forward pair (`sum_revK_zScore`), and
`E_J 2^(-s) = 1` (`sum_two_rpow_neg_sPair`).
-/

namespace Irrev.Repl.Single

open Finset

variable {Ω : Type*} [Fintype Ω]
variable {π : Ω → ℝ} {P K : Ω → Ω → ℝ} {T : ℕ} {w : Fin T → ℝ}

theorem locSucc_le_locA (J : (Fin (T + 1) → Ω) → Fin T) :
    locSucc π P K T w J ≤ locA π P K T w :=
  le_ciSup (Finite.bddAbove_range _) J

theorem le_locA (hS : Setting π P K) (hw : IsPrior w) (γ : ℝ) :
    uTail π P K T w γ - (2 : ℝ) ^ (-γ) ≤ locA π P K T w := by
  obtain ⟨J, hJ⟩ := exists_locSucc_ge hS hw γ
  exact hJ.trans (locSucc_le_locA J)

theorem locA_le (hS : Setting π P K) (hw : IsPrior w) (γ : ℝ) :
    locA π P K T w ≤ uTail π P K T w (-γ) + (2 : ℝ) ^ (-γ) := by
  have := nonempty_of_prior hw
  exact ciSup_le (fun J => locSucc_le hS hw γ J)

/-- Success of a randomized estimator: `ρ ω j` is the probability of answering `j` on `ω`. -/
noncomputable def locSuccRand (π : Ω → ℝ) (P K : Ω → Ω → ℝ) (T : ℕ) (w : Fin T → ℝ)
    (ρ : (Fin (T + 1) → Ω) → Fin T → ℝ) : ℝ :=
  ∑ j, w j * ∑ ω, ρ ω j * lawQ π P K T j ω

/-- Randomized estimators do not beat deterministic ones. -/
theorem locSuccRand_le_locA (hw : IsPrior w)
    (ρ : (Fin (T + 1) → Ω) → Fin T → ℝ) (hρ0 : ∀ ω j, 0 ≤ ρ ω j) (hρ1 : ∀ ω, ∑ j, ρ ω j = 1) :
    locSuccRand π P K T w ρ ≤ locA π P K T w := by
  have := nonempty_of_prior hw
  choose J hJ using fun ω : Fin (T + 1) → Ω =>
    Finset.exists_max_image Finset.univ (fun j => w j * lawQ π P K T j ω) Finset.univ_nonempty
  refine le_trans ?_ (locSucc_le_locA J)
  rw [locSucc_eq, locSuccRand]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  calc ∑ j, w j * (ρ ω j * lawQ π P K T j ω)
      ≤ ∑ j, ρ ω j * (w (J ω) * lawQ π P K T (J ω) ω) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have := (hJ ω).2 j (Finset.mem_univ j)
        have h0 := hρ0 ω j
        calc w j * (ρ ω j * lawQ π P K T j ω) = ρ ω j * (w j * lawQ π P K T j ω) := by ring
          _ ≤ ρ ω j * (w (J ω) * lawQ π P K T (J ω) ω) := mul_le_mul_of_nonneg_left this h0
    _ = w (J ω) * lawQ π P K T (J ω) ω := by rw [← Finset.sum_mul, hρ1 ω, one_mul]

/-- **Theorem 7** (one changed transition), eq. (14). -/
theorem theorem7 (hS : Setting π P K) (hw : IsPrior w) (γ : ℝ) :
    uTail π P K T w γ - (2 : ℝ) ^ (-γ) ≤ detV π P K T w ∧
      detV π P K T w ≤ uTail π P K T w (-γ) + (1 / 2) * (2 : ℝ) ^ (-γ / 2) ∧
      uTail π P K T w γ - (2 : ℝ) ^ (-γ) ≤ locA π P K T w ∧
      locA π P K T w ≤ uTail π P K T w (-γ) + (2 : ℝ) ^ (-γ) :=
  ⟨detV_ge hS hw γ, detV_le hS hw γ, le_locA hS hw γ, locA_le hS hw γ⟩

/-! ## The reversed kernel -/

/-- The stationary reversed kernel `P* x y = π y P y x / π x`. -/
noncomputable def revK (π : Ω → ℝ) (P : Ω → Ω → ℝ) (x y : Ω) : ℝ := π y * P y x / π x

/-- The pair statistic `s(x, y) = log₂ (π x P x y / (π y P y x))` (bits). -/
noncomputable def sPair (π : Ω → ℝ) (P : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  Real.logb 2 (π x * P x y / (π y * P y x))

/-- `P*` satisfies the hypotheses of Theorem 7 for every positive stationary chain. -/
theorem setting_revK (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1) (hP : ∀ x y, 0 < P x y)
    (hPs : ∀ x, ∑ y, P x y = 1) (hπP : ∀ y, ∑ x, π x * P x y = π y) :
    Setting π P (revK π P) where
  pi_nonneg x := (hπ x).le
  pi_sum := hπ1
  P_pos := hP
  P_sum := hPs
  K_nonneg x y := div_nonneg (mul_nonneg (hπ y).le (hP y x).le) (hπ x).le
  K_sum x := by
    simp only [revK, ← Finset.sum_div, hπP x]
    exact div_self (hπ x).ne'
  pi_K y := by
    have : ∀ x, π x * revK π P x y = π y * P y x := by
      intro x
      simp only [revK]
      field_simp [(hπ x).ne']
    simp only [this, ← Finset.mul_sum, hPs y, mul_one]
  pi_P := hπP

/-- For `K = P*` the law of `Z` under `π x K x y` is the law of `s` under the forward pair. -/
theorem sum_revK_zScore (hπ : ∀ x, 0 < π x) (g : ℝ → ℝ) :
    ∑ x, ∑ y, π x * revK π P x y * g (zScore P (revK π P) x y) =
      ∑ x, ∑ y, π x * P x y * g (sPair π P x y) := by
  have h1 : ∀ x y, π x * revK π P x y * g (zScore P (revK π P) x y) =
      π y * P y x * g (sPair π P y x) := by
    intro x y
    have hx := (hπ x).ne'
    have e1 : π x * revK π P x y = π y * P y x := by
      simp only [revK]
      field_simp
    have e2 : zScore P (revK π P) x y = sPair π P y x := by
      simp only [zScore, sPair, revK]
      rw [div_div]
    rw [e1, e2]
  simp only [h1]
  exact Finset.sum_comm

/-- `E_J 2^(-s) = 1` under the forward pair. -/
theorem sum_two_rpow_neg_sPair (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1)
    (hP : ∀ x y, 0 < P x y) (hPs : ∀ x, ∑ y, P x y = 1) :
    ∑ x, ∑ y, π x * P x y * (2 : ℝ) ^ (-sPair π P x y) = 1 := by
  have h1 : ∀ x y, π x * P x y * (2 : ℝ) ^ (-sPair π P x y) = π y * P y x := by
    intro x y
    have ha := mul_pos (hπ x) (hP x y)
    have hb := mul_pos (hπ y) (hP y x)
    rw [sPair, Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (div_pos ha hb)]
    field_simp [(hπ x).ne', (hP x y).ne']
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hPs, mul_one]
  exact hπ1

/-- For `K = P*`, `u± = ∑ j, w j * Pr_J{s > -log₂ w j ± γ}` under the forward pair. -/
theorem uTail_revK (hπ : ∀ x, 0 < π x) (c : ℝ) :
    uTail π P (revK π P) T w c = ∑ j, w j * ∑ x, ∑ y,
      if -Real.logb 2 (w j) + c < sPair π P x y then π x * P x y else 0 := by
  unfold uTail
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  have := sum_revK_zScore (P := P) hπ
    (fun z => if -Real.logb 2 (w j) + c < z then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  exact this

end Irrev.Repl.Single
