import IrrevReplBlockTests
import IrrevReplSingleLaw

/-! # Corollary 8 on the block example

Corollary 8 of "What does the graph decide? A replacement theorem for hidden communication on
graphs" (search for one reversed step at a uniform position among `T = ⌈2^{r n}⌉`) is proved
in `IrrevReplSingleLaw` in a conditional form: along positive stationary chains with
`E_J s / n → σ̄` and `E_J |s - E_J s| ≤ e_n n`, `e_n → 0`, detection and localization tend to
one below `σ̄` and to zero above it. This module discharges both hypotheses on the block
example (`IrrevReplConcExample`), indexed by the number `m` of blocks: `E_J s = m Γ_p`
exactly, and the deviation bound is the rate of Lemma 2 already used for Theorem 4.

## Main results
* `isPosChain_pair`: the block chain is positive and stationary.
* `meanS_pair`, `sigmaSeq_pair`: `E_J s = m Γ_p` and `σ_m = Γ_p` for `m ≥ 1`.
* `search_blocks`: **Corollary 8 on the block family**: for `r > 0`, `r ≠ Γ_p`, detection and
  localization of one reversed step among `⌈2^{r m}⌉` positions tend to one exactly when
  `r < Γ_p`, and tend to zero when `r > Γ_p`. Per site (`n = 2m`) the threshold is `Γ_p / 2`.
-/

noncomputable section

namespace Irrev.Repl

open Finset Filter Topology Irrev Irrev.Cap.Upper Irrev.Repl.Conc Irrev.Repl.Single

theorem isPosChain_pair {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsPosChain (uniformLaw : Config (Fin m × Bool) → ℝ) (pairKernel p) where
  pi_pos x := by
    unfold uniformLaw
    positivity
  pi_sum := sum_uniformLaw_pair
  P_pos := pairKernel_pos hp0 hp1
  P_sum := sum_pairKernel_row hp0 hp1
  pi_P := (isStationary_pair p).invariant

theorem meanS_pair {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    meanS (uniformLaw : Config (Fin m × Bool) → ℝ) (pairKernel p) = m * asymConst p := by
  rw [← relEnt_rev_pair hp0 hp1]
  rfl

theorem devS_pair_le {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    devS (uniformLaw : Config (Fin m × Bool) → ℝ) (pairKernel p) ≤ blockRate p m * m := by
  have h := (pair_scores_absDev (m := m) hp0 hp).1
  have hcard : (Fintype.card (Fin m × Bool) : ℝ) = 2 * m := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have hdev : devS (uniformLaw : Config (Fin m × Bool) → ℝ) (pairKernel p) =
      expectJ (pairKernel (m := m) p) uniformLaw
        (fun x y => |asymScore (pairKernel p) uniformLaw x y -
          expectJ (pairKernel (m := m) p) uniformLaw (asymScore (pairKernel p) uniformLaw)|) :=
    rfl
  rw [hdev]
  refine h.trans (le_of_eq ?_)
  rw [hcard, blockRate]
  ring

theorem sigmaSeq_pair {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 0 < m) :
    sigmaSeq (fun m => (uniformLaw : Config (Fin m × Bool) → ℝ))
      (fun m => pairKernel (m := m) p) m = asymConst p := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold sigmaSeq
  rw [meanS_pair hp0 hp1]
  field_simp

theorem tendsto_sigmaSeq_pair {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (sigmaSeq (fun m => (uniformLaw : Config (Fin m × Bool) → ℝ))
      (fun m => pairKernel (m := m) p)) atTop (𝓝 (asymConst p)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (sigmaSeq_pair hp0 hp1 hm).symm

/-- **Corollary 8 on the block family.** For `0 < p < 1/2`, `r > 0` and `r ≠ Γ_p`, one
reversed step among `⌈2^{r m}⌉` uniform positions in the chain with `m` blocks is detected,
and localized, with probability tending to one exactly when `r < Γ_p`; above `Γ_p` both tend
to zero. -/
theorem search_blocks {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {r : ℝ} (hr : 0 < r)
    (hne : r ≠ asymConst p) :
    (Tendsto (searchV (fun m => (uniformLaw : Config (Fin m × Bool) → ℝ))
        (fun m => pairKernel (m := m) p) r) atTop (𝓝 1) ↔ r < asymConst p) ∧
    (Tendsto (searchA (fun m => (uniformLaw : Config (Fin m × Bool) → ℝ))
        (fun m => pairKernel (m := m) p) r) atTop (𝓝 1) ↔ r < asymConst p) ∧
    (asymConst p < r →
      Tendsto (searchV (fun m => (uniformLaw : Config (Fin m × Bool) → ℝ))
        (fun m => pairKernel (m := m) p) r) atTop (𝓝 0) ∧
      Tendsto (searchA (fun m => (uniformLaw : Config (Fin m × Bool) → ℝ))
        (fun m => pairKernel (m := m) p) r) atTop (𝓝 0)) := by
  have hp1 : p < 1 := by linarith
  have hC : ∀ m, IsPosChain (uniformLaw : Config (Fin m × Bool) → ℝ) (pairKernel p) :=
    fun _ => isPosChain_pair hp0 hp1
  have hD : ∀ m, devS (uniformLaw : Config (Fin m × Bool) → ℝ) (pairKernel p) ≤
      blockRate p m * m := fun _ => devS_pair_le hp0 hp.le
  obtain ⟨h1, h2⟩ := search_threshold hC hr (tendsto_sigmaSeq_pair hp0 hp1) hne
    (tendsto_blockRate p) hD
  exact ⟨h1, h2, fun hlt =>
    search_strong_converse hC hr (tendsto_sigmaSeq_pair hp0 hp1) hlt (tendsto_blockRate p) hD⟩

end Irrev.Repl
