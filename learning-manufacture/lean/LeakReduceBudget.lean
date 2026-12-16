import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Sqrt

/-! # Budgets (consensus.tex, §§19–22)

Explicit inequalities behind the budgets of the adaptive reduction. The polynomial-time
computability of the constructions and the gate count `(q k s log N)^{C_*}` are not formalized;
what is checked here is every exponent comparison and every finite count the paper uses to fit
the queries into the promised inputs of consensus avoidance.

Main results
* `budget_exponents` (§21): with `ℓ ∈ [8/α, 8/α + 1]`, `β = α/1024`, `τ = α²/10000`,
  `κ = τ/10`: `256β + 2κ + ℓτ + 1/ℓ < α`, `2τ < β/2`, `τ ≤ β`, and `κ < τ/2` (so the binary
  degree `N^{κ+o(1)}` fits below `⌊√t⌋ = N^{τ/2 - o(1)}`).
* `corollary_exponents` (§22): with `0 < ρ ≤ 1/2`, `β = αρ/1024`, `κ = βρ/10`:
  `2κ + 128β/ρ < α` (size `N^{1+α}`) and `κ < α` (depth).
* `seed_count` (§19): `L = 2^D` with `D = ⌈(128/ρ) log₂ R⌉` satisfies `L ≤ 2 R^{128/ρ}`.
* `compile_budget` (§20): with `32 ℓ (t+1) ≤ 2^{c₀}`, `B₀ = 2^{m₀-c₀}`, `d₀ = ℓ(B₀ - 1)`,
  `Q = 2^{m₀}`: `32 t d₀ < Q`, `32 t < Q`, and every `D ≤ max(t d₀, t) + 2` has `4D + 1 ≤ Q`, so
  `D` good points exist among the more than `(Q - 1)/4` good nonzero `z`.
* `threshold_budget` (§21): if `(2p + 2)² ≤ R`, then `⌊√R⌋/2 + p ≤ ⌊√(R + p)⌋`, i.e. the
  `2^p` masks keep `2^{H+p} ≤ 2^{⌊√r⌋}` for `H = ⌊R^{1/2}/2⌋`, `r = R + p`.
* `design_exponent` (§19): `ρ/5 + 0.6ρ < ρ`, so `m' 2^j = O(R^{0.8ρ})` is below `H = ⌊R^ρ/2⌋`.
-/

namespace Leak.Reduce

/-- **Exponents of §21.** -/
theorem budget_exponents {α ℓ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hℓ : 8 / α ≤ ℓ)
    (hℓ' : ℓ ≤ 8 / α + 1) :
    let β := α / 1024
    let τ := α ^ 2 / 10000
    let κ := τ / 10
    256 * β + 2 * κ + ℓ * τ + 1 / ℓ < α ∧ 2 * τ < β / 2 ∧ τ ≤ β ∧ κ < τ / 2 := by
  intro β τ κ
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have h1 : 1 / ℓ ≤ α / 8 := by
    rw [div_le_div_iff₀ hℓpos (by norm_num)]
    rw [div_le_iff₀ hα0] at hℓ
    linarith
  have h2 : ℓ * τ ≤ 9 * α / 10000 := by
    have : ℓ * α ≤ 8 + α := by
      have := mul_le_mul_of_nonneg_right hℓ' hα0.le
      rw [add_mul, div_mul_cancel₀ _ hα0.ne', one_mul] at this
      exact this
    simp only [τ]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [β, κ, τ] at *
    nlinarith
  · simp only [β, τ]; nlinarith
  · simp only [β, τ]; nlinarith
  · simp only [κ, τ]; nlinarith [sq_pos_of_pos hα0]

/-- **Exponents of §22** (explicit samplers). -/
theorem corollary_exponents {α ρ : ℝ} (hα0 : 0 < α) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    let β := α * ρ / 1024
    let κ := β * ρ / 10
    2 * κ + 128 * β / ρ < α ∧ κ < α := by
  intro β κ
  have hβ : 128 * β / ρ = α / 8 := by simp only [β]; field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [hβ]; simp only [κ, β]; nlinarith [mul_pos hα0 hρ0, mul_pos (mul_pos hα0 hρ0) hρ0]
  · simp only [κ, β]; nlinarith [mul_pos hα0 hρ0, mul_pos (mul_pos hα0 hρ0) hρ0]

/-- **Number of seeds of the extractor** (§19): `2^{⌈(128/ρ) log₂ R⌉} ≤ 2 R^{128/ρ}`. -/
theorem seed_count {R ρ : ℝ} (hR : 1 ≤ R) (hρ : 0 < ρ) :
    (2 : ℝ) ^ ⌈128 / ρ * Real.logb 2 R⌉₊ ≤ 2 * R ^ (128 / ρ) := by
  have hy : 0 ≤ 128 / ρ * Real.logb 2 R :=
    mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hR)
  have hceil : (⌈128 / ρ * Real.logb 2 R⌉₊ : ℝ) ≤ 128 / ρ * Real.logb 2 R + 1 :=
    (Nat.ceil_lt_add_one hy).le
  rw [← Real.rpow_natCast]
  calc (2 : ℝ) ^ (⌈128 / ρ * Real.logb 2 R⌉₊ : ℝ) ≤ 2 ^ (128 / ρ * Real.logb 2 R + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    _ = 2 * R ^ (128 / ρ) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (128 / ρ), Real.rpow_mul
          (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
        ring

/-- **The budget of one small lookup** (§20). -/
theorem compile_budget {t ℓ m₀ c₀ : ℕ} (hℓ : 1 ≤ ℓ) (hc : 32 * ℓ * (t + 1) ≤ 2 ^ c₀)
    (hcm : c₀ ≤ m₀) :
    32 * (t * (ℓ * (2 ^ (m₀ - c₀) - 1))) < 2 ^ m₀ ∧ 32 * t < 2 ^ m₀ ∧
      ∀ D, D ≤ max (t * (ℓ * (2 ^ (m₀ - c₀) - 1))) t + 2 → 4 * D + 1 ≤ 2 ^ m₀ := by
  have hQ : 2 ^ m₀ = 2 ^ c₀ * 2 ^ (m₀ - c₀) := by rw [← pow_add, Nat.add_sub_cancel' hcm]
  have hB : 1 ≤ 2 ^ (m₀ - c₀) := Nat.one_le_two_pow
  have h1 : 32 * (t * (ℓ * (2 ^ (m₀ - c₀) - 1))) < 2 ^ m₀ := by
    rw [hQ]
    have : t * (ℓ * (2 ^ (m₀ - c₀) - 1)) < (t + 1) * (ℓ * 2 ^ (m₀ - c₀)) := by
      have : ℓ * (2 ^ (m₀ - c₀) - 1) < ℓ * 2 ^ (m₀ - c₀) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      calc t * (ℓ * (2 ^ (m₀ - c₀) - 1)) ≤ t * (ℓ * 2 ^ (m₀ - c₀)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ < (t + 1) * (ℓ * 2 ^ (m₀ - c₀)) := by
            have : 0 < ℓ * 2 ^ (m₀ - c₀) := by positivity
            nlinarith
    calc 32 * (t * (ℓ * (2 ^ (m₀ - c₀) - 1))) < 32 * ((t + 1) * (ℓ * 2 ^ (m₀ - c₀))) := by
          omega
      _ = 32 * ℓ * (t + 1) * 2 ^ (m₀ - c₀) := by ring
      _ ≤ 2 ^ c₀ * 2 ^ (m₀ - c₀) := Nat.mul_le_mul_right _ hc
  have h2 : 32 * t < 2 ^ m₀ := by
    rw [hQ]
    calc 32 * t < 32 * ℓ * (t + 1) := by nlinarith
      _ ≤ 2 ^ c₀ := hc
      _ ≤ 2 ^ c₀ * 2 ^ (m₀ - c₀) := Nat.le_mul_of_pos_right _ hB
  have hQ32 : 32 ≤ 2 ^ m₀ := by
    rw [hQ]
    calc 32 ≤ 32 * ℓ * (t + 1) := by nlinarith
      _ ≤ 2 ^ c₀ := hc
      _ ≤ 2 ^ c₀ * 2 ^ (m₀ - c₀) := Nat.le_mul_of_pos_right _ hB
  refine ⟨h1, h2, fun D hD => ?_⟩
  have hmax : 32 * max (t * (ℓ * (2 ^ (m₀ - c₀) - 1))) t < 2 ^ m₀ := by
    rcases le_total (t * (ℓ * (2 ^ (m₀ - c₀) - 1))) t with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  omega

/-- **Masks within the witness threshold** (§21). -/
theorem threshold_budget {R p : ℕ} (h : (2 * p + 2) ^ 2 ≤ R) :
    Nat.sqrt R / 2 + p ≤ Nat.sqrt (R + p) := by
  have h1 : 2 * p + 2 ≤ Nat.sqrt R := Nat.le_sqrt'.mpr h
  have h2 : Nat.sqrt R ≤ Nat.sqrt (R + p) := Nat.sqrt_le_sqrt (by omega)
  omega

/-- **Design exponent** (§19). -/
theorem design_exponent {ρ : ℝ} (hρ : 0 < ρ) : ρ / 5 + 0.6 * ρ < ρ := by linarith

end Leak.Reduce
