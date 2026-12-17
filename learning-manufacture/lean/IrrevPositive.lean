import IrrevPositivePanels
import IrrevPositiveCut

/-! # Theorem 1, positive implications: local inference on hyperfinite families

Main results
* `estimable_of_labeling`: on one graph, a partition into blocks of at most `k` sites with `b`
  boundary sites makes `σ` estimable within `b L / n`, `h` within `b / n` and the kernel
  predictable within `b L / n` from the local data at budget `k`, uniformly over the systems
  (1)–(2) (`Admissible G R η`), where `L = log₂ (1/η)`.
* `hyperfinite_local_inference`: Theorem 1, (1) ⇒ (2), (3), (4). On a hyperfinite family of
  degree at most `D`, for every range `R`, noise bound `η > 0` and accuracy `ε > 0` there is a
  budget `k`, the same for every graph of the family, making `σ`, `h` and the transition law
  estimable within `ε` uniformly over (1)–(2).
* `hyperfinite_local_inference_uniform`: the same restricted to uniform stationary laws.
-/

noncomputable section

namespace Irrev.Positive

open Finset Irrev

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Estimates from a fixed partition: the errors of eq. (6) and of the predictor `2^{-b} A`. -/
theorem estimable_of_labeling (G : SimpleGraph V) (R : ℕ) {η : ℝ} (hη0 : 0 < η) {c : V → V}
    {k : ℕ} (hc : IsBlockLabeling c k) :
    EstimableWithin (Admissible G R η) k
        (numBoundary G R c * Real.logb 2 (1 / η) / Fintype.card V) timeAsymmetry ∧
      EstimableWithin (Admissible G R η) k (numBoundary G R c / Fintype.card V) entropyRate ∧
        KernelPredictable (Admissible G R η) k
          (numBoundary G R c * Real.logb 2 (1 / η) / Fintype.card V) := by
  refine ⟨⟨asymmetryEstimator G R c, fun P π h => ?_⟩, ⟨entropyEstimator G R c, fun P π h => ?_⟩,
    ⟨kernelPredictor G R c, fun P π h => ?_⟩⟩
  · obtain ⟨S, rfl⟩ := h.isLocal
    rw [asymmetryEstimator_localData S h.stationary h.pos hc, abs_sub_comm]
    exact abs_timeAsymmetry_sub_le S h.stationary h.pos h.noise hη0 c
  · obtain ⟨S, rfl⟩ := h.isLocal
    rw [entropyEstimator_localData S h.stationary h.pos hc, abs_sub_comm]
    obtain ⟨h1, h2⟩ := blockEntropy_bounds S h.stationary h.pos c
    rw [abs_of_nonneg h1]
    exact h2
  · obtain ⟨S, rfl⟩ := h.isLocal
    obtain ⟨hpos, hsum, hlog⟩ := kernelPredictor_spec S h.stationary h.pos h.noise hη0 hc
    exact ⟨hpos, hsum, fun x y => div_le_div_of_nonneg_right (hlog x y) (Nat.cast_nonneg _)⟩

/-- Local inference on one graph from a bound on `a_k(G)`: if
`2 (D+1)^R a_k(G) (max L 0 + 1) ≤ ε` then the local data at budget `max k 1` determine `σ`, `h`
and the kernel within `ε`. -/
theorem locallyInferable_of_aK (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hD : MaxDegreeLE G D) (R : ℕ) {η : ℝ} (hη0 : 0 < η) (k : ℕ) {ε : ℝ}
    (hk : 2 * (D + 1) ^ R * aK G k * (max (Real.logb 2 (1 / η)) 0 + 1) ≤ ε) :
    LocallyInferable (Admissible G R η) (max k 1) ε := by
  obtain ⟨c, hc, hb⟩ := exists_labeling_boundary_le hD R k
  have h := estimable_of_labeling G R hη0 hc
  set L := Real.logb 2 (1 / η)
  set β := (numBoundary G R c : ℝ) / Fintype.card V
  have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hM : 0 ≤ max L 0 := le_max_right _ _
  have hβ : β * (max L 0 + 1) ≤ ε :=
    (mul_le_mul_of_nonneg_right hb (by linarith)).trans hk
  have hβL : (numBoundary G R c : ℝ) * L / Fintype.card V ≤ ε := by
    rw [mul_div_right_comm]
    change β * L ≤ ε
    nlinarith [le_max_left L 0]
  exact ⟨h.1.of_le hβL, h.2.1.of_le (by nlinarith), h.2.2.of_le hβL⟩

/-- **Theorem 1, positive implications.** On a hyperfinite family of graphs of degree at most
`D`, for every range `R`, noise bound `η > 0` and accuracy `ε > 0`, one budget `k` (independent
of the graph, hence of `n`) makes the time asymmetry `σ`, the entropy rate `h` and the transition
law estimable to accuracy `ε` from the local data, uniformly over all systems (1)–(2). -/
theorem hyperfinite_local_inference {ι : Type*} (𝒢 : ι → FinGraph) {D : ℕ}
    (hD : BoundedDegree 𝒢 D) (hyp : Hyperfinite 𝒢) (R : ℕ) {η : ℝ} (hη0 : 0 < η) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k, ∀ i, LocallyInferable (Admissible (𝒢 i).G R η) k ε := by
  set M : ℝ := 2 * (D + 1) ^ R * (max (Real.logb 2 (1 / η)) 0 + 1)
  have hM : 0 < M := by
    have : (0 : ℝ) ≤ max (Real.logb 2 (1 / η)) 0 := le_max_right _ _
    positivity
  obtain ⟨k, hk⟩ := hyp (ε / M) (div_pos hε hM)
  refine ⟨max k 1, fun i => locallyInferable_of_aK (𝒢 i).G (hD i) R hη0 k ?_⟩
  have := mul_le_mul_of_nonneg_left (hk i) hM.le
  rw [mul_div_cancel₀ _ hM.ne'] at this
  calc 2 * (D + 1) ^ R * aK (𝒢 i).G k * (max (Real.logb 2 (1 / η)) 0 + 1)
      = M * aK (𝒢 i).G k := by ring
    _ ≤ ε := this

/-- Theorem 1, positive implications, restricted to uniform stationary laws. -/
theorem hyperfinite_local_inference_uniform {ι : Type*} (𝒢 : ι → FinGraph) {D : ℕ}
    (hD : BoundedDegree 𝒢 D) (hyp : Hyperfinite 𝒢) (R : ℕ) {η : ℝ} (hη0 : 0 < η) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k, ∀ i, LocallyInferable (AdmissibleUniform (𝒢 i).G R η) k ε := by
  obtain ⟨k, hk⟩ := hyperfinite_local_inference 𝒢 hD hyp R hη0 hε
  exact ⟨k, fun i => (hk i).mono fun _ _ h => h.toAdmissible⟩

end Irrev.Positive
