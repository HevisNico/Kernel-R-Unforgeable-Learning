import IrrevReplSingleLaw

/-! # A sanity instance: one reversed step of a three-state cycle

The chain on `Fin 3` moves `x ↦ x + 1` with probability `1 - 2ε` and to each other state with
probability `ε`; it is positive and doubly stochastic, so the uniform law is stationary
(`isPosChain_cyc`). Forward steps have `s = log₂ ((1 - 2ε) / ε)`, so the lower bound of
Theorem 7 with a single position (`T = 1`) gives `V ≥ 1 - 2ε - 2^(-γ)` for `γ < s`
(`detVRev_cyc_ge`). Along `ε = 1 / (k + 3)` the detection criterion tends to one
(`tendsto_detVRev_cyc`): the lower bound of (14) is not vacuous.
-/

namespace Irrev.Repl.Single

open Finset Filter Topology

/-- The three-state cycle kernel. -/
noncomputable def cycP (ε : ℝ) (x y : Fin 3) : ℝ := if y = x + 1 then 1 - 2 * ε else ε

/-- The uniform law on `Fin 3`. -/
noncomputable def cycPi : Fin 3 → ℝ := fun _ => 1 / 3

theorem isPosChain_cyc {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    IsPosChain cycPi (cycP ε) where
  pi_pos _ := by norm_num [cycPi]
  pi_sum := by
    simp only [cycPi, Fin.sum_univ_three]
    norm_num
  P_pos x y := by
    unfold cycP
    split_ifs <;> linarith
  P_sum x := by
    fin_cases x <;> simp [cycP, Fin.sum_univ_three] <;> ring
  pi_P y := by
    fin_cases y <;> simp [cycPi, cycP, Fin.sum_univ_three] <;> ring

theorem sPair_cyc_fwd {ε : ℝ} (h0 : 0 < ε) (x : Fin 3) :
    sPair cycPi (cycP ε) x (x + 1) = Real.logb 2 ((1 - 2 * ε) / ε) := by
  have hx : x ≠ x + 1 + 1 := by
    fin_cases x <;> decide
  simp only [sPair, cycPi, cycP, ite_true, hx, ite_false]
  congr 1
  field_simp

theorem tailS_cyc_ge {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {γ : ℝ}
    (hγ : γ < Real.logb 2 ((1 - 2 * ε) / ε)) : 1 - 2 * ε ≤ tailS cycPi (cycP ε) γ := by
  have hC := isPosChain_cyc h0 h1
  have hnn : ∀ x y, 0 ≤ (if γ < sPair cycPi (cycP ε) x y then cycPi x * cycP ε x y else 0) := by
    intro x y
    split_ifs
    · exact (mul_pos (hC.pi_pos x) (hC.P_pos x y)).le
    · exact le_rfl
  unfold tailS
  calc 1 - 2 * ε = ∑ x : Fin 3, cycPi x * cycP ε x (x + 1) := by
        simp only [cycPi, cycP, ite_true, Fin.sum_univ_three]
        ring
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        have hle := Finset.single_le_sum
          (f := fun y => if γ < sPair cycPi (cycP ε) x y then cycPi x * cycP ε x y else 0)
          (fun y _ => hnn x y) (Finset.mem_univ (x + 1))
        simp only [sPair_cyc_fwd h0 x, ite_eq_left hγ] at hle
        exact hle

/-- Theorem 7 for one reversed step of the cycle: `V ≥ 1 - 2ε - 2^(-γ)` for `γ < s`. -/
theorem detVRev_cyc_ge {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {γ : ℝ}
    (hγ : γ < Real.logb 2 ((1 - 2 * ε) / ε)) :
    1 - 2 * ε - (2 : ℝ) ^ (-γ) ≤ detVRev cycPi (cycP ε) 1 := by
  have h := (law15 (isPosChain_cyc h0 h1) one_pos γ).1
  simp only [Nat.cast_one, Real.logb_one, zero_add] at h
  linarith [tailS_cyc_ge h0 h1 hγ]

/-- Along `ε = 1 / (k + 3)` the detection criterion of one reversed step tends to one. -/
theorem tendsto_detVRev_cyc :
    Tendsto (fun k : ℕ => detVRev cycPi (cycP (1 / ((k : ℝ) + 3))) 1) atTop (𝓝 1) := by
  have hlow : ∀ k : ℕ, 1 - 4 * (1 / ((k : ℝ) + 1)) ≤
      detVRev cycPi (cycP (1 / ((k : ℝ) + 3))) 1 := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
    have h1 : 1 / ((k : ℝ) + 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hratio : (1 - 2 * (1 / ((k : ℝ) + 3))) / (1 / ((k : ℝ) + 3)) = (k : ℝ) + 1 := by
      field_simp
      ring
    have hγ : Real.logb 2 ((k : ℝ) + 1) - 1 <
        Real.logb 2 ((1 - 2 * (1 / ((k : ℝ) + 3))) / (1 / ((k : ℝ) + 3))) := by
      rw [hratio]
      linarith
    have h := detVRev_cyc_ge h0 h1 hγ
    have hpow : (2 : ℝ) ^ (-(Real.logb 2 ((k : ℝ) + 1) - 1)) = 2 / ((k : ℝ) + 1) := by
      rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    rw [hpow] at h
    have h3 : 2 * (1 / ((k : ℝ) + 3)) ≤ 2 * (1 / ((k : ℝ) + 1)) := by
      gcongr
      linarith
    have h4 : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
    linarith
  have hup : ∀ k : ℕ, detVRev cycPi (cycP (1 / ((k : ℝ) + 3))) 1 ≤ 1 := by
    intro k
    have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
    have h1 : 1 / ((k : ℝ) + 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact detV_le_one (isPosChain_cyc h0 h1).setting (isPrior_wUnif one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this

end Irrev.Repl.Single
