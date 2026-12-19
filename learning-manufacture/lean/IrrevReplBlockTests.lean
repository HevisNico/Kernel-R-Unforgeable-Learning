import IrrevReplConcExample
import IrrevReplTestAsym

/-! # Theorem 4 on the block example

The simultaneous pattern tests of Theorem 4 ("What does the graph decide? A replacement theorem
for hidden communication on graphs", eqs. (11) and (12)) are proved in `IrrevReplTestAsym`
under one hypothesis on the sequence of systems: the mean deviation of the two scores,
`meanDev = E_J(|s - Σ| + |i - I|)`, is at most `e_k n` with `e_k → 0`. This module discharges
that hypothesis on the block example of the note (`IrrevReplConcExample`): `m` blocks `(a, b)`,
`a'` a fresh fair bit, `b' = a`, every site then flipped at rate `p`. That system satisfies
`P² = Π` with `P ≠ Π`, so Lemma 2 applies and gives the deviation bound with
`e = 2 · devRate(...)(n) → 0`.

## Main results
* `meanDev_pair_le`: `meanDev ≤ 2 · devRate(...)(n) · n` for every number of blocks.
* `theorem4_blocks`: **Theorem 4 on the block family** (`m → ∞`, any horizons `T_m`): the
  forward acceptance tends to one, and once `e_m < 1` the exponents of all `3^T` patterns and
  of all mixtures are known up to an explicit error that tends to zero.
* `patternExp_blocks`: on this family `d_w / (n T) = a_w · Γ_p / 2 + b_w · C_1 / 2`, with
  `a_w` and `b_w` the fractions of reversed and reset steps; both rates are positive.
-/

noncomputable section

namespace Irrev.Repl

open Finset Filter Topology Irrev Irrev.Cap.Upper Irrev.Repl.Conc Irrev.Repl.Test

theorem pairKernel_pos {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : Config (Fin m × Bool)) : 0 < pairKernel p x y := by
  refine Finset.prod_pos fun v _ => ?_
  unfold pairFactor flipProb
  split_ifs <;> linarith

theorem sum_pairKernel_row {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : Config (Fin m × Bool)) : ∑ y, pairKernel p x y = 1 := by
  rw [← flipDyn_pairIdeal_kernel hp0.le hp1.le]
  exact LocalDynamics.sum_kernel _ x

/-- The deviation interface of Theorem 4 holds on the block example, by Lemma 2. -/
theorem meanDev_pair_le {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    meanDev (pairKernel (m := m) p) uniformLaw ≤
      2 * devRate (scoreLip 1 1 p * (((1 : ℕ) + 1 : ℝ) ^ (2 * 1) + ((1 : ℕ) + 1 : ℝ) ^ (3 * 1)))
        (scoreLip 1 1 p) (Fintype.card (Fin m × Bool)) * Fintype.card (Fin m × Bool) := by
  obtain ⟨h1, h2⟩ := pair_scores_absDev (m := m) hp0 hp
  have hsplit : meanDev (pairKernel (m := m) p) uniformLaw =
      expectJ (pairKernel (m := m) p) uniformLaw
          (fun x y => |asymScore (pairKernel p) uniformLaw x y -
            expectJ (pairKernel (m := m) p) uniformLaw (asymScore (pairKernel p) uniformLaw)|) +
        expectJ (pairKernel (m := m) p) uniformLaw
          (fun x y => |infoDensity (pairKernel p) uniformLaw x y -
            expectJ (pairKernel (m := m) p) uniformLaw
              (infoDensity (pairKernel p) uniformLaw)|) := by
    unfold meanDev scoreDev expectJ
    simp only [mul_add, Finset.sum_add_distrib]
    rfl
  rw [hsplit]
  linarith

theorem devRate_nonneg {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (n : ℕ) : 0 ≤ devRate K L n := by
  unfold devRate
  positivity

theorem memoryRate_pair {m : ℕ} (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    memoryRate (pairKernel (m := m) p) uniformLaw = capOne p / 2 := by
  unfold memoryRate
  rw [mutualInfo_pair hp0 hp1]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp

/-- The rate of the deviation bound on the block family with `m` blocks. -/
def blockRate (p : ℝ) (m : ℕ) : ℝ :=
  2 * devRate (scoreLip 1 1 p * (((1 : ℕ) + 1 : ℝ) ^ (2 * 1) + ((1 : ℕ) + 1 : ℝ) ^ (3 * 1)))
    (scoreLip 1 1 p) (Fintype.card (Fin m × Bool))

theorem blockRate_nonneg {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (m : ℕ) :
    0 ≤ blockRate p m := by
  have hL : 0 ≤ scoreLip 1 1 p := by
    unfold scoreLip
    exact mul_nonneg (by positivity) (logOdds_nonneg hp0 hp)
  exact mul_nonneg (by norm_num) (devRate_nonneg (mul_nonneg hL (by positivity)) hL _)

theorem tendsto_blockRate (p : ℝ) : Tendsto (blockRate p) atTop (𝓝 0) := by
  have hcard : Tendsto (fun m : ℕ => Fintype.card (Fin m × Bool)) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_id
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, id]
    omega
  have h := ((tendsto_devRate (scoreLip 1 1 p *
    (((1 : ℕ) + 1 : ℝ) ^ (2 * 1) + ((1 : ℕ) + 1 : ℝ) ^ (3 * 1))) (scoreLip 1 1 p)).comp
      hcard).const_mul 2
  rw [mul_zero] at h
  exact h

/-- **Theorem 4 on the block family.** For `0 < p < 1/2` and any horizons `T_m`, the systems
with `m` blocks satisfy the conclusion of `theorem4_asymptotic` with the explicit rate
`e_m = blockRate p m → 0`. -/
theorem theorem4_blocks {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (T : ℕ → ℕ) :
    Tendsto (fun m => fwdMass (pairKernel (m := m) p) uniformLaw (T m) (blockRate p m)) atTop
        (𝓝 1) ∧
    Tendsto (fun m => expErr (pairKernel (m := m) p) uniformLaw (T m) (blockRate p m)) atTop
        (𝓝 0) ∧
    (∀ m, blockRate p m < 1 → ∀ w : Fin (T m) → Step,
      |-Real.logb 2 (∑ ω ∈ acceptAt (pairKernel (m := m) p) uniformLaw (T m) (blockRate p m),
            patternLaw (pairKernel p) uniformLaw w ω) /
          (Fintype.card (Fin m × Bool) * T m) -
        patternExp (pairKernel (m := m) p) uniformLaw w / (Fintype.card (Fin m × Bool) * T m)| ≤
        expErr (pairKernel (m := m) p) uniformLaw (T m) (blockRate p m)) ∧
    (∀ m, blockRate p m < 1 → ∀ ν : (Fin (T m) → Step) → ℝ, (∀ w, 0 ≤ ν w) → ∑ w, ν w = 1 →
      |-Real.logb 2 (∑ ω ∈ acceptAt (pairKernel (m := m) p) uniformLaw (T m) (blockRate p m),
            mixLaw (pairKernel p) uniformLaw ν ω) /
          (Fintype.card (Fin m × Bool) * T m) -
        mixExp (pairKernel (m := m) p) uniformLaw ν / (Fintype.card (Fin m × Bool) * T m)| ≤
        expErr (pairKernel (m := m) p) uniformLaw (T m) (blockRate p m)) :=
  theorem4_asymptotic (V := fun m => Fin m × Bool) (P := fun m => pairKernel (m := m) p)
    (π := fun _ => uniformLaw) (fun _ => pairKernel_pos hp0 (by linarith))
    (fun _ => sum_pairKernel_row hp0 (by linarith)) (fun _ => isStationary_pair p) T
    (blockRate_nonneg hp0 hp.le) (tendsto_blockRate p) (fun _ => meanDev_pair_le hp0 hp.le)

/-- On the block family the pattern exponents are explicit: `d_w / (n T)` is
`a_w · Γ_p / 2 + b_w · C_1 / 2`, and both rates are positive for `0 < p < 1/2`. -/
theorem patternExp_blocks {m : ℕ} (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {T : ℕ}
    (w : Fin T → Step) :
    patternExp (pairKernel (m := m) p) uniformLaw w / (Fintype.card (Fin m × Bool) * T) =
      (numRev w / T : ℝ) * (asymConst p / 2) + (numReset w / T : ℝ) * (capOne p / 2) ∧
    0 < asymConst p / 2 ∧ 0 < capOne p / 2 := by
  refine ⟨?_, by linarith [asymConst_pos hp0 hp], by linarith [capOne_pos (p := p) hp.ne]⟩
  rw [patternExp_div (isStationary_pair p) (pairKernel_pos hp0 (by linarith)),
    timeAsymmetry_pair hm hp0 (by linarith), memoryRate_pair hm hp0 (by linarith)]

end Irrev.Repl
