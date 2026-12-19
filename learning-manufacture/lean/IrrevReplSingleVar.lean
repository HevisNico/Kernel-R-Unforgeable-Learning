import IrrevReplSingleBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Theorem 7: the upper bound for detection

Paper page 15, last part of the proof of (14). With `τ > 0`:
* `smallPart j = w j L j 1{w j L j ≤ τ}` (the paper's `B j`), `condMean j x` its mean given the
  first site `x` of step `j` (the paper's `a j ≤ w j`), `incr j = smallPart j - condMean j`;
* `mart ω = ∑ j, incr j (step j)` (the paper's `W`): its increments are orthogonal under `F`
  (Markov property, `sum_pathW_edge_mul_edge_eq_zero`), so `E_F W² ≤ ∑ j, E_F B j² ≤ τ`;
* `V = E_F[(∑ j, w j L j - 1)₊] ≤ u₋ + E_F W₊ = u₋ + E_F |W| / 2 ≤ u₋ + √τ / 2`.
-/

namespace Irrev.Repl.Single

open Finset

variable {Ω : Type*} [Fintype Ω]
variable {π : Ω → ℝ} {P K : Ω → Ω → ℝ} {T : ℕ} {w : Fin T → ℝ}

/-- The part of the weighted ratio at most `τ`. -/
noncomputable def smallPart (P K : Ω → Ω → ℝ) {T : ℕ} (w : Fin T → ℝ) (τ : ℝ) (j : Fin T)
    (x y : Ω) : ℝ :=
  if τ < w j * (K x y / P x y) then 0 else w j * (K x y / P x y)

/-- The mean of `smallPart j` given the first site of step `j`. -/
noncomputable def condMean (P K : Ω → Ω → ℝ) {T : ℕ} (w : Fin T → ℝ) (τ : ℝ) (j : Fin T)
    (x : Ω) : ℝ :=
  ∑ y, P x y * smallPart P K w τ j x y

/-- The centred increment of step `j`. -/
noncomputable def incr (P K : Ω → Ω → ℝ) {T : ℕ} (w : Fin T → ℝ) (τ : ℝ) (j : Fin T)
    (x y : Ω) : ℝ :=
  smallPart P K w τ j x y - condMean P K w τ j x

/-- The sum of the centred increments along a path. -/
noncomputable def mart (P K : Ω → Ω → ℝ) {T : ℕ} (w : Fin T → ℝ) (τ : ℝ)
    (ω : Fin (T + 1) → Ω) : ℝ :=
  ∑ j, incr P K w τ j (ω j.castSucc) (ω j.succ)

theorem smallPart_nonneg (hS : Setting π P K) (hw : IsPrior w) (τ : ℝ) (j : Fin T) (x y : Ω) :
    0 ≤ smallPart P K w τ j x y := by
  unfold smallPart
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hw.nonneg j) (div_nonneg (hS.K_nonneg x y) (hS.P_pos x y).le)

omit [Fintype Ω] in
theorem smallPart_le (τ : ℝ) (j : Fin T) (x y : Ω) (hτ : 0 ≤ τ) :
    smallPart P K w τ j x y ≤ τ := by
  unfold smallPart
  split_ifs with h
  · exact hτ
  · exact not_lt.mp h

omit [Fintype Ω] in
theorem smallPart_add_bigPart (τ : ℝ) (j : Fin T) (x y : Ω) :
    smallPart P K w τ j x y + bigPart P K w τ j x y = w j * (K x y / P x y) := by
  unfold smallPart bigPart
  split_ifs <;> ring

theorem condMean_le (hS : Setting π P K) (hw : IsPrior w) (τ : ℝ) (j : Fin T) (x : Ω) :
    condMean P K w τ j x ≤ w j := by
  unfold condMean
  calc ∑ y, P x y * smallPart P K w τ j x y ≤ ∑ y, P x y * (w j * (K x y / P x y)) := by
        refine Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (hS.P_pos x y).le)
        have := smallPart_add_bigPart (P := P) (K := K) (w := w) τ j x y
        linarith [bigPart_nonneg hS hw τ j x y]
    _ = w j := by
        have : ∀ y, P x y * (w j * (K x y / P x y)) = w j * K x y := by
          intro y
          field_simp [(hS.P_pos x y).ne']
        simp only [this, ← Finset.mul_sum, hS.K_sum, mul_one]

theorem sum_P_incr (hS : Setting π P K) (τ : ℝ) (j : Fin T) (x : Ω) :
    ∑ y, P x y * incr P K w τ j x y = 0 := by
  simp only [incr, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hS.P_sum, one_mul]
  unfold condMean
  ring

/-- `∑ y, P x y * incr² ≤ τ * condMean`: the conditional variance is at most the second moment. -/
theorem sum_P_incr_sq_le (hS : Setting π P K) (hw : IsPrior w) {τ : ℝ} (hτ : 0 ≤ τ)
    (j : Fin T) (x : Ω) :
    ∑ y, P x y * (incr P K w τ j x y * incr P K w τ j x y) ≤ τ * condMean P K w τ j x := by
  set m := condMean P K w τ j x with hm
  have expand : ∑ y, P x y * (incr P K w τ j x y * incr P K w τ j x y) =
      ∑ y, P x y * (smallPart P K w τ j x y * smallPart P K w τ j x y) - m * m := by
    have h1 : ∀ y, P x y * (incr P K w τ j x y * incr P K w τ j x y) =
        P x y * (smallPart P K w τ j x y * smallPart P K w τ j x y) -
          2 * m * (P x y * smallPart P K w τ j x y) + m * m * P x y := by
      intro y
      simp only [incr, ← hm]
      ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS.P_sum]
    rw [← condMean, ← hm]
    ring
  have hsq : ∀ y, P x y * (smallPart P K w τ j x y * smallPart P K w τ j x y) ≤
      τ * (P x y * smallPart P K w τ j x y) := by
    intro y
    have h0 := smallPart_nonneg hS hw τ j x y
    have h1 := smallPart_le (P := P) (K := K) (w := w) τ j x y hτ
    have hP := (hS.P_pos x y).le
    have : smallPart P K w τ j x y * smallPart P K w τ j x y ≤ τ * smallPart P K w τ j x y :=
      mul_le_mul_of_nonneg_right h1 h0
    nlinarith
  rw [expand]
  calc ∑ y, P x y * (smallPart P K w τ j x y * smallPart P K w τ j x y) - m * m
      ≤ ∑ y, P x y * (smallPart P K w τ j x y * smallPart P K w τ j x y) := by
        nlinarith [mul_self_nonneg m]
    _ ≤ ∑ y, τ * (P x y * smallPart P K w τ j x y) := Finset.sum_le_sum (fun y _ => hsq y)
    _ = τ * m := by rw [← Finset.mul_sum, hm, condMean]

/-- `E_F W = 0`. -/
theorem sum_lawF_mart (hS : Setting π P K) (τ : ℝ) :
    ∑ ω, lawF π P T ω * mart P K w τ ω = 0 := by
  simp only [mart, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [sum_lawF_edge hS j]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  simp only [mul_assoc, ← Finset.mul_sum, sum_P_incr hS τ j x, mul_zero]

/-- `E_F W² ≤ τ`: orthogonal increments. -/
theorem sum_lawF_mart_sq (hS : Setting π P K) (hw : IsPrior w) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ ω, lawF π P T ω * mart P K w τ ω ^ 2 ≤ τ := by
  have hc : ∀ (j : Fin T) x, ∑ y, (fun _ : ℕ => P) j x y * incr P K w τ j x y = 0 :=
    fun j x => sum_P_incr hS τ j x
  calc ∑ ω, lawF π P T ω * mart P K w τ ω ^ 2
      = ∑ i, ∑ j, ∑ ω, lawF π P T ω * (incr P K w τ i (ω i.castSucc) (ω i.succ) *
          incr P K w τ j (ω j.castSucc) (ω j.succ)) := by
        have hsq : ∀ ω, mart P K w τ ω ^ 2 = ∑ i, ∑ j,
            incr P K w τ i (ω i.castSucc) (ω i.succ) *
              incr P K w τ j (ω j.castSucc) (ω j.succ) := by
          intro ω
          rw [sq, mart, Finset.sum_mul_sum]
        simp only [hsq, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ ω, lawF π P T ω * (incr P K w τ i (ω i.castSucc) (ω i.succ) *
          incr P K w τ i (ω i.castSucc) (ω i.succ)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          rcases lt_or_gt_of_ne hji with h | h
          · simp only [mul_comm (incr P K w τ i _ _)]
            exact sum_pathW_edge_mul_edge_eq_zero π (fun _ => P) j i h _ _
              (fun _ x => hS.P_sum x) (hc i)
          · exact sum_pathW_edge_mul_edge_eq_zero π (fun _ => P) i j h _ _
              (fun _ x => hS.P_sum x) (hc j)
        · intro h
          exact absurd (Finset.mem_univ i) h
    _ ≤ ∑ i, τ * w i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [sum_lawF_edge hS i (fun x y => incr P K w τ i x y * incr P K w τ i x y)]
        calc ∑ x, ∑ y, π x * P x y * (incr P K w τ i x y * incr P K w τ i x y)
            = ∑ x, π x * ∑ y, P x y * (incr P K w τ i x y * incr P K w τ i x y) := by
              simp only [Finset.mul_sum, mul_assoc]
          _ ≤ ∑ x, π x * (τ * w i) := by
              refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_
                (hS.pi_nonneg x))
              exact (sum_P_incr_sq_le hS hw hτ i x).trans
                (mul_le_mul_of_nonneg_left (condMean_le hS hw τ i x) hτ)
          _ = τ * w i := by rw [← Finset.sum_mul, hS.pi_sum, one_mul]
    _ = τ := by rw [← Finset.mul_sum, hw.sum_one, mul_one]

/-- `(E_F |W|)² ≤ E_F W²`. -/
theorem sq_sum_lawF_abs_le (hS : Setting π P K) (f : (Fin (T + 1) → Ω) → ℝ) :
    (∑ ω, lawF π P T ω * |f ω|) ^ 2 ≤ ∑ ω, lawF π P T ω * f ω ^ 2 := by
  set m := ∑ ω, lawF π P T ω * |f ω| with hm
  have h0 : 0 ≤ ∑ ω, lawF π P T ω * (|f ω| - m) ^ 2 :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (lawF_nonneg hS ω) (sq_nonneg _))
  have h1 : ∀ ω, lawF π P T ω * (|f ω| - m) ^ 2 =
      lawF π P T ω * f ω ^ 2 - 2 * m * (lawF π P T ω * |f ω|) + m ^ 2 * lawF π P T ω := by
    intro ω
    have : |f ω| ^ 2 = f ω ^ 2 := sq_abs _
    rw [sub_sq, this]
    ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_lawF hS] at h0
  rw [← hm] at h0
  nlinarith

theorem max_zero_eq (t : ℝ) : max t 0 = (t + |t|) / 2 := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]
    ring
  · rw [max_eq_left h, abs_of_nonneg h]
    ring

/-- Pointwise: `(∑ j, w j L j - 1)₊ ≤ ∑ j, (w j L j)1{w j L j > τ} + W₊`. -/
theorem max_ratio_le (hS : Setting π P K) (hw : IsPrior w) (τ : ℝ) (ω : Fin (T + 1) → Ω) :
    max (∑ j, w j * lr P K T j ω - 1) 0 ≤
      ∑ j, bigPart P K w τ j (ω j.castSucc) (ω j.succ) + max (mart P K w τ ω) 0 := by
  have hdec : ∑ j, w j * lr P K T j ω = ∑ j, bigPart P K w τ j (ω j.castSucc) (ω j.succ) +
      mart P K w τ ω + ∑ j, condMean P K w τ j (ω j.castSucc) := by
    simp only [mart, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := smallPart_add_bigPart (P := P) (K := K) (w := w) τ j (ω j.castSucc) (ω j.succ)
    simp only [lr, incr]
    linarith
  have hmean : ∑ j, condMean P K w τ j (ω j.castSucc) ≤ 1 := by
    rw [← hw.sum_one]
    exact Finset.sum_le_sum (fun j _ => condMean_le hS hw τ j _)
  have hbig : 0 ≤ ∑ j, bigPart P K w τ j (ω j.castSucc) (ω j.succ) :=
    Finset.sum_nonneg (fun j _ => bigPart_nonneg hS hw τ j _ _)
  refine max_le ?_ ?_
  · rw [hdec]
    linarith [le_max_left (mart P K w τ ω) 0]
  · linarith [le_max_right (mart P K w τ ω) 0]

/-- Detection: `V ≤ tailW τ + √τ / 2` for every `τ > 0`. -/
theorem detV_le_of_pos (hS : Setting π P K) (hw : IsPrior w) {τ : ℝ} (hτ : 0 < τ) :
    detV π P K T w ≤ tailW π P K w τ + (1 / 2) * Real.sqrt τ := by
  have hV : detV π P K T w =
      ∑ ω, lawF π P T ω * max (∑ j, w j * lr P K T j ω - 1) 0 := by
    rw [detV, tvDist_eq_sum_max _ _ (by rw [sum_lawF hS, sum_lawMix hS hw])]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [mul_max_of_nonneg _ _ (lawF_nonneg hS ω), lawMix_eq hS, mul_zero, mul_sub, mul_one]
  have hW : ∑ ω, lawF π P T ω * max (mart P K w τ ω) 0 ≤ (1 / 2) * Real.sqrt τ := by
    have habs : ∑ ω, lawF π P T ω * |mart P K w τ ω| ≤ Real.sqrt τ := by
      have h1 := (sq_sum_lawF_abs_le hS (mart P K w τ)).trans (sum_lawF_mart_sq hS hw hτ.le)
      exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
    have e : ∀ ω, lawF π P T ω * max (mart P K w τ ω) 0 =
        (lawF π P T ω * mart P K w τ ω + lawF π P T ω * |mart P K w τ ω|) / 2 := by
      intro ω
      rw [max_zero_eq]
      ring
    simp only [e]
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_lawF_mart hS τ]
    linarith
  rw [hV]
  calc ∑ ω, lawF π P T ω * max (∑ j, w j * lr P K T j ω - 1) 0
      ≤ ∑ ω, (∑ j, lawF π P T ω * bigPart P K w τ j (ω j.castSucc) (ω j.succ) +
          lawF π P T ω * max (mart P K w τ ω) 0) := by
        refine Finset.sum_le_sum (fun ω _ => ?_)
        rw [← Finset.mul_sum, ← mul_add]
        exact mul_le_mul_of_nonneg_left (max_ratio_le hS hw τ ω) (lawF_nonneg hS ω)
    _ = tailW π P K w τ + ∑ ω, lawF π P T ω * max (mart P K w τ ω) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, sum_lawF_bigPart hS]
    _ ≤ tailW π P K w τ + (1 / 2) * Real.sqrt τ := by linarith

theorem sqrt_two_rpow_neg (γ : ℝ) : Real.sqrt ((2 : ℝ) ^ (-γ)) = (2 : ℝ) ^ (-γ / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- Upper bound for detection in (14): `V ≤ u₋ + (1/2) 2 ^ (-γ/2)`. -/
theorem detV_le (hS : Setting π P K) (hw : IsPrior w) (γ : ℝ) :
    detV π P K T w ≤ uTail π P K T w (-γ) + (1 / 2) * (2 : ℝ) ^ (-γ / 2) := by
  rw [uTail_eq_tailW hS hw, ← sqrt_two_rpow_neg]
  exact detV_le_of_pos hS hw (Real.rpow_pos_of_pos (by norm_num) _)

end Irrev.Repl.Single
