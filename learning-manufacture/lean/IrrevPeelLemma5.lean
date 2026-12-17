import IrrevPeelPlace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The geometric input of Lemma 5

The first paragraph of the proof of Lemma 5 in `arrow.tex` (PR 126): with `r = 2s + j`,
`C = v_j`, `k = ⌊K/C⌋` and `u = (1+γ)^j / v_{2s}`, every set `S` of at most `k` centers has
`|B ∩ B_r(S)| ≥ u |S|`, and `j` can be chosen with `u ≥ 2 log₂ v_{2r} + 4`. Centers sharing a
source within distance `r` are at distance at most `2r`, and each center has at most `v_{2r}`
centers within distance `2r`. These are the hypotheses of the abstract counting form of Lemma 5,
with rows the centers, columns the sources and allowed entries the pairs at distance at most `r`.
-/

namespace Irrev
namespace Peel

open Finset Filter Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An exponential beats a linear function: for `q > 1` and `W > 0` some `j` has
`c₁ j + c₀ ≤ q^j / W`. -/
theorem exists_linear_le_pow_div {q W : ℝ} (hq : 1 < q) (hW : 0 < W) (c₁ c₀ : ℝ) :
    ∃ j : ℕ, c₁ * j + c₀ ≤ q ^ j / W := by
  have h1 : Tendsto (fun j : ℕ => (j : ℝ) ^ 1 / q ^ j) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 hq
  have hq0 : 0 < q := by linarith
  have h2 : Tendsto (fun j : ℕ => (q⁻¹) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hq0.le) (inv_lt_one_of_one_lt₀ hq)
  have h3 : Tendsto (fun j : ℕ => W * (c₁ * ((j : ℝ) ^ 1 / q ^ j) + c₀ * (q⁻¹) ^ j)) atTop
      (𝓝 (W * (c₁ * 0 + c₀ * 0))) :=
    ((h1.const_mul c₁).add (h2.const_mul c₀)).const_mul W
  simp only [mul_zero, add_zero] at h3
  obtain ⟨j, hj⟩ := (h3.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨j, ?_⟩
  have hqj : 0 < q ^ j := pow_pos hq0 j
  rw [le_div_iff₀ hW]
  have hinv : (q⁻¹) ^ j * q ^ j = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
  have hdiv : (j : ℝ) ^ 1 / q ^ j * q ^ j = j := by rw [div_mul_cancel₀ _ hqj.ne', pow_one]
  have : W * (c₁ * j + c₀) = W * (c₁ * ((j : ℝ) ^ 1 / q ^ j) + c₀ * (q⁻¹) ^ j) * q ^ j := by
    calc W * (c₁ * j + c₀) = W * (c₁ * ((j : ℝ) ^ 1 / q ^ j * q ^ j) + c₀ * ((q⁻¹) ^ j * q ^ j)) := by
          rw [hdiv, hinv, mul_one]
      _ = W * (c₁ * ((j : ℝ) ^ 1 / q ^ j) + c₀ * (q⁻¹) ^ j) * q ^ j := by ring
  rw [mul_comm, this]
  nlinarith

/-- **Choice of `j` in Lemma 5.** For `γ > 0` there is `j` with
`u = (1+γ)^j / v_{2s} ≥ 2 log₂ v_{2r} + 4`, `r = 2s + j`, `v_i = (D+1)^i`. -/
theorem exists_growth_radius {γ : ℝ} (hγ : 0 < γ) (D s : ℕ) :
    ∃ j : ℕ, 2 * Real.logb 2 (((D + 1) ^ (2 * (2 * s + j)) : ℕ) : ℝ) + 4 ≤
      (1 + γ) ^ j / (((D + 1) ^ (2 * s) : ℕ) : ℝ) := by
  set L := Real.logb 2 ((D : ℝ) + 1)
  obtain ⟨j, hj⟩ := exists_linear_le_pow_div (q := 1 + γ) (W := (((D + 1) ^ (2 * s) : ℕ) : ℝ))
    (by linarith) (by positivity) (4 * L) (8 * s * L + 4)
  refine ⟨j, ?_⟩
  have : 2 * Real.logb 2 (((D + 1) ^ (2 * (2 * s + j)) : ℕ) : ℝ) + 4 =
      4 * L * j + (8 * s * L + 4) := by
    push_cast
    rw [Real.logb_pow]
    push_cast
    ring
  rw [this]
  exact hj

section Interface

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `B ∩ B_r(S)` is the set of sources within distance `r` of some center of `S`: the allowed
columns of the rows `S`. -/
theorem inter_ball_eq_filter (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (B S : Finset V) (r : ℕ) :
    B ∩ ball Γ r S = B.filter (fun c => ∃ i ∈ S, c ∈ ball Γ r {i}) := by
  ext c
  rw [mem_inter, mem_filter, ball_eq_biUnion, mem_biUnion]

/-- At most `v_t` points of any set lie within distance `t` of a given point. -/
theorem card_filter_mem_ball_le (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {D : ℕ}
    (hD : ∀ v, Γ.degree v ≤ D) (A : Finset V) (t : ℕ) (i : V) :
    #(A.filter (fun x => x ∈ ball Γ t {i})) ≤ (D + 1) ^ t :=
  (card_le_card (fun _ hx => (mem_filter.1 hx).2)).trans (card_ball_singleton_le hD t i)

/-- **Geometric input of Lemma 5.** On the region of `exists_regionData`, with `s = 8 v_4`,
`γ = a/(2D)` and `D ≥ 1`, `a > 0`, there is `j` such that, for `r = 2s + j`,
`u = (1+γ)^j / v_{2s}` and `Δ = v_{2r}`:
* `u ≥ 2 log₂ Δ + 4`;
* every `S ⊆ H` (in particular every set of centers) with `|S| ≤ ⌊K / v_j⌋` has at least `u |S|`
  sources within distance `r`;
* two centers sharing a source within distance `r` are at distance at most `2r`, and each center
  has at most `Δ` centers within distance `2r`. -/
theorem RegionData.lemma5_input {D K : ℕ} {a : ℝ} {H A B : Finset V}
    (h : RegionData G D K a H A B) (hD : ∀ v, G.degree v ≤ D) (hD0 : 0 < D) (ha : 0 < a) :
    ∃ j : ℕ,
      2 * Real.logb 2 (((D + 1) ^ (2 * (2 * (8 * (D + 1) ^ 4) + j)) : ℕ) : ℝ) + 4 ≤
        (1 + a / (2 * D)) ^ j / (((D + 1) ^ (2 * (8 * (D + 1) ^ 4)) : ℕ) : ℝ) ∧
      (∀ S ⊆ H, #S ≤ K / (D + 1) ^ j →
        (1 + a / (2 * D)) ^ j / (((D + 1) ^ (2 * (8 * (D + 1) ^ 4)) : ℕ) : ℝ) * #S ≤
          #(B.filter (fun c => ∃ i ∈ S,
            c ∈ ball (restrict G H) (2 * (8 * (D + 1) ^ 4) + j) {i}))) ∧
      (∀ i i' c, c ∈ ball (restrict G H) (2 * (8 * (D + 1) ^ 4) + j) {i} →
        c ∈ ball (restrict G H) (2 * (8 * (D + 1) ^ 4) + j) {i'} →
        i' ∈ ball (restrict G H) (2 * (2 * (8 * (D + 1) ^ 4) + j)) {i}) ∧
      (∀ i, #(A.filter (fun x => x ∈ ball (restrict G H) (2 * (2 * (8 * (D + 1) ^ 4) + j)) {i})) ≤
        (D + 1) ^ (2 * (2 * (8 * (D + 1) ^ 4) + j))) := by
  have hγ : 0 < a / (2 * D) := by
    have : (0 : ℝ) < D := by exact_mod_cast hD0
    positivity
  obtain ⟨j, hj⟩ := exists_growth_radius hγ D (8 * (D + 1) ^ 4)
  refine ⟨j, hj, fun S hS hSk => ?_, fun i i' c hi hi' => mem_ball_two_mul_of_mem_ball hi hi',
    fun i => card_filter_mem_ball_le _ (fun v => degree_restrict_le hD v) A _ i⟩
  rw [← inter_ball_eq_filter]
  exact h.covering hD ha.le hS hSk

end Interface

end Peel
end Irrev
