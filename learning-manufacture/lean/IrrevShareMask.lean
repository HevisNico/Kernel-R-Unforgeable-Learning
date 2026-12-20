import IrrevShareMaskPath
import IrrevShareMaskLemma11
import IrrevShareMaskMemory

/-!
# Masks for the large-budget constructions: main statements

"When does shared randomness change what a graph can hide?", sections "Paths with a strict limit
on every draw" (Lemma 7), "Masks for the two large-budget constructions" (Lemma 11, the common
distance estimate (mindist)) and "Attaining both time-asymmetry bounds". Entry module of the
part; the statements are proved in the modules below.

* `IrrevShareMaskLemma7`, **Lemma 7**:
  - `exists_rowsIndependent`, `exists_kWiseUniform`: if `∑_{j=1}^t C(m, j) < 2^d`, some `m × d`
    binary matrix has every set of at most `t` rows independent, so any `t` coordinates of
    `AU ⊕ E` are independent fair bits;
  - `sum_choose_le`, `sum_choose_lt_two_pow`: `∑_{j=1}^t C(ct, j) ≤ (ec)^t < 2^{Lt}` when
    `log₂(ec) < L`.
* `IrrevShareMaskDist`, the common distance estimate:
  - `expect_minDist_ge` (eq. (mindist)): `E min_v |Z ⊕ Av| ≥ min_v E |Z ⊕ Av| - √(n d ln 2 / 2)`
    for independent coordinates of any biases;
  - `logb_noiseLaw_le`: `log q(Z) ≤ n log(1-p) - ℓ min_v |Z ⊕ Av|`.
* `IrrevShareMaskAffine`, the rules `Y = L X ⊕ AU ⊕ E`:
  - `isSharedSystem_boolKernel`, `coinRecords_boolKernel`: shared systems under the bit budget
    `d`, with coin records when the rows of `A` are `k`-wise independent;
  - `timeAsymmetry_boolKernel_ge`:
    `σ ≥ -d/n - h(p) - log(1-p) + (ℓ/n) E min_v |Z ⊕ Av|` for the reverse residual `Z`;
  - `timeAsymmetry_le_of_isSharedSystem`: `σ ≤ log₂(1/p)` for every shared system, so the
    suprema `asymSh`, `asymCoinSh` are over bounded sets (`le_asymCoinSh`, `le_asymSh`).
* `IrrevShareMaskPath`, **one edge per pair suffices**: `pairs_attain`, `path_attains`,
  `le_asymCoinSh_path`, `le_asymSh_path`: `σ ≥ Γ - d/n - ℓ √(d ln 2 / (2n))` on the path.
* `IrrevShareMaskHalf`, **half reset, half permutation**: `halfReset_attains`:
  `σ ≥ (1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))` on the edgeless graph.
* `IrrevShareMaskLemma11`, **Lemma 11**: `exists_balanced` (finite form), `lemma11_condition`,
  `lemma11`; `halfReset_le_asymCoinSh`, `halfReset_le_asymSh`, `lemma11_halfReset`.
* `IrrevShareMaskMemory`, the rule `Y = X ⊕ z ⊕ AU ⊕ E`: `shift_attains`, `le_memSh_shift`:
  `m₁ ≥ C₁ - d/n` on every graph; `memoryRate_le_one_of_isSharedSystem` bounds `memSh`.

This module puts the lower bounds of the two families side by side in the regime of Lemma 11
(`regime_lower_bounds`): `m = ck`, `n = 2m`, `d = Lk`, `L = ⌈log₂(2ec)⌉ + 2`.
-/

noncomputable section

open Finset

namespace Irrev.Share.Mask

open Irrev Irrev.Cap

theorem logb_lt_widthRatio (c : ℕ) :
    Real.logb 2 (Real.exp 1 * (2 * c : ℕ)) < widthRatio c := by
  have h := Nat.le_ceil (Real.logb 2 (2 * Real.exp 1 * c))
  unfold widthRatio
  push_cast
  rw [show Real.exp 1 * (2 * c) = 2 * Real.exp 1 * c by ring]
  linarith

/-- In the regime of Lemma 11, Lemma 7 applies at width `k` on all `n = 2ck` rows. -/
theorem sum_choose_lt_widthRatio {c k : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) :
    ∑ j ∈ Icc 1 k, (2 * (c * k)).choose j < 2 ^ (widthRatio c * k) := by
  have h := sum_choose_lt_two_pow (c := 2 * c) (t := k) (L := widthRatio c) (by omega) hk
    (logb_lt_widthRatio c)
  rwa [show 2 * c * k = 2 * (c * k) by ring] at h

/-- **The lower bounds of Theorem 10 at one width.** For every `ε > 0` and `0 < p ≤ 1/2`, for
sufficiently large `c` and then large `k`, with `n = 2ck` sites and the bit budget `d = Lk`,
`L = ⌈log₂(2ec)⌉ + 2`:
* on the path at range one, `Γ - d/n - ℓ √(d ln 2 / (2n)) ≤ asymCoinSh`;
* on the edgeless graph at every range,
  `(1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n)) ≤ asymCoinSh`;
* on both graphs at every range, `C₁ - d/n ≤ memSh`. -/
theorem regime_lower_bounds {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ c₀ : ℕ, ∀ c, c₀ ≤ c → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      (Upper.asymConst p - (widthRatio c * k : ℕ) / (2 * c * k) -
          Upper.logOdds p * √((widthRatio c * k : ℕ) * Real.log 2 / (2 * (2 * c * k))) ≤
        asymCoinSh (SimpleGraph.pathGraph (c * k * 2)) p (bitBudget (widthRatio c * k : ℕ)) 1 k) ∧
      (∀ R, (1 - ((2 : ℝ) ^ (widthRatio c * k))⁻¹) * (1 / 2 - ε) * Upper.asymConst p -
          (widthRatio c * k : ℕ) / (2 * c * k) -
          Upper.logOdds p * √((widthRatio c * k : ℕ) * Real.log 2 / (2 * (2 * c * k))) ≤
        asymCoinSh (⊥ : SimpleGraph (Fin 2 × Fin (c * k))) p
          (bitBudget (widthRatio c * k : ℕ)) R k) ∧
      (∀ R, capAlpha 1 p - (widthRatio c * k : ℕ) / (2 * c * k) ≤
        memSh (SimpleGraph.pathGraph (c * k * 2)) p (bitBudget (widthRatio c * k : ℕ)) R k) ∧
      (∀ R, capAlpha 1 p - (widthRatio c * k : ℕ) / (2 * c * k) ≤
        memSh (⊥ : SimpleGraph (Fin 2 × Fin (c * k))) p (bitBudget (widthRatio c * k : ℕ)) R k)
      := by
  obtain ⟨c₀, hc₀⟩ := lemma11_halfReset hε hp0 hp
  refine ⟨c₀ + 1, fun c hc => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ c (by omega)
  refine ⟨k₀ + 1, fun k hk => ?_⟩
  have hc1 : 1 ≤ c := by omega
  have hk1 : 1 ≤ k := by omega
  have hS := sum_choose_lt_widthRatio hc1 hk1
  have hck : 0 < c * k := Nat.mul_pos (by omega) (by omega)
  have hp1 : p < 1 := by linarith
  have e2 : c * k * 2 = 2 * (c * k) := by ring
  refine ⟨?_, fun R => ?_, fun R => ?_, fun R => ?_⟩
  · have h := le_asymCoinSh_path hck (d := widthRatio c * k) (k := k) (by rwa [e2]) hp0 hp
    convert h using 4 <;> push_cast <;> ring
  · have h := hk₀ k (by omega) R
    convert h using 4 <;> push_cast <;> ring
  · have : Nonempty (Fin (c * k * 2)) := ⟨⟨0, by omega⟩⟩
    have h := le_memSh_shift (SimpleGraph.pathGraph (c * k * 2)) R (d := widthRatio c * k)
      (k := k) (by simpa only [Fintype.card_fin, e2] using hS) hp0 hp1
    simp only [Fintype.card_fin] at h
    convert h using 3
    push_cast
    ring
  · have : Nonempty (Fin (c * k)) := ⟨⟨0, hck⟩⟩
    have h := le_memSh_shift (⊥ : SimpleGraph (Fin 2 × Fin (c * k))) R (d := widthRatio c * k)
      (k := k) (by simpa only [Fintype.card_prod, Fintype.card_fin] using hS) hp0 hp1
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    convert h using 3
    push_cast
    ring

end Irrev.Share.Mask
