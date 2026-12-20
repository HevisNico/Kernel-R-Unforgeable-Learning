import IrrevShareEdgeHalf
import IrrevShareEdgeNoise

/-!
# The upper bounds of Theorem 10 for shared systems

"When does shared randomness change what a graph can hide?", Theorem 10:

> The separate optima in (limits) are as follows, also with coin records for time asymmetry and
> all movable records for prediction.
>
> | Family          | `M`   | `D`   | `P_α` | `A`   |
> |-----------------|-------|-------|-------|-------|
> | Paths           | `C_1` | `C_1` | `C_α` | `Γ`   |
> | Edgeless graphs | `C_1` | `C_1` | `C_α` | `Γ/2` |
>
> The last upper bound holds on every finite edgeless graph even without observation
> constraints or a budget.

This module collects the upper bounds of the table, which hold at every finite size, radius,
budget `k` and signal budget (the optima are limits of these quantities, so the bounds pass to
them).

* The final noise (`IrrevShareEdgeNoise`): `M_{R,k}(G) ≤ C_1`, `D_{R,k}(G) ≤ C_1` and
  `P_{α,R,k}(G) ≤ C_α` on every graph.
* Symmetric panels (`IrrevShareEdgeSym`): `A_{R,k}(G) ≤ Γ` for maximum degree `D` and
  `k ≥ (D+1)^R`, also with coin records.
* Isolated sites (`IrrevShareEdgeHalf`): every shared system on an edgeless graph, with any
  signal and no observation constraint, has `σ ≤ Γ min(r̄, 1 - r̄) ≤ Γ / 2`, where `r̄` is the
  mean reset probability of its site maps (`timeAsymmetry_le_of_isSharedSystem_bot`); hence
  `A_{R,k} ≤ Γ / 2`, also with coin records.

## Main results
* `sharedSh_le`: on every graph of maximum degree `D`, for `k ≥ (D+1)^R`,
  `M ≤ C_1`, `D ≤ C_1`, `P_α ≤ C_α`, `A ≤ Γ`, and `≤ Γ` with coin records.
* `edgelessSh_le`: on every edgeless graph, for all `R` and `k`,
  `M ≤ C_1`, `D ≤ C_1`, `P_α ≤ C_α`, `A ≤ Γ / 2`, and `≤ Γ / 2` with coin records.
* `timeAsymmetry_le_half_of_edgeless`: `σ ≤ Γ / 2` for every shared system on an edgeless graph.
* `edgeless_nonempty`: the class of shared systems on an edgeless graph is nonempty under every
  signal budget allowing a constant signal, with mean reset probability `1/2` for the example.
-/

namespace Irrev.Share.Edge

open Irrev Irrev.Cap Irrev.Cap.Upper
open scoped ENNReal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Theorem 10, upper bounds common to both families.** On every graph of maximum degree `D`,
for `k ≥ (D+1)^R` and every signal budget: `M ≤ C_1`, `D ≤ C_1`, `P_α ≤ C_α`, `A ≤ Γ`, and the
time asymmetry with coin records is at most `Γ`. -/
theorem sharedSh_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hD : MaxDegreeLE G D) {R k : ℕ} (hk : (D + 1) ^ R ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) (B : SignalBudget) {α : ℝ≥0∞} (hα : α ≠ 0) :
    memSh G p B R k ≤ capOne p ∧ gapSh G p B R k ≤ capOne p ∧
      predSh G p B R k α ≤ capAlpha α p ∧ asymSh G p B R k ≤ asymConst p ∧
      asymCoinSh G p B R k ≤ asymConst p :=
  ⟨memSh_le G R p B hp0 (by linarith) k, gapSh_le G R p B k,
    predSh_le G R p B hp0.le (by linarith) k hα, asymSh_le hD hk hp0 hp B,
    asymCoinSh_le hD hk hp0 hp B⟩

/-- **Theorem 10, edgeless graphs.** On every edgeless graph, for all `R`, `k` and every signal
budget: `M ≤ C_1`, `D ≤ C_1`, `P_α ≤ C_α`, `A ≤ Γ / 2`, and the time asymmetry with coin records
is at most `Γ / 2`. -/
theorem edgelessSh_le [Nonempty V] (R k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (B : SignalBudget) {α : ℝ≥0∞} (hα : α ≠ 0) :
    memSh (⊥ : SimpleGraph V) p B R k ≤ capOne p ∧ gapSh (⊥ : SimpleGraph V) p B R k ≤ capOne p ∧
      predSh (⊥ : SimpleGraph V) p B R k α ≤ capAlpha α p ∧
      asymSh (⊥ : SimpleGraph V) p B R k ≤ asymConst p / 2 ∧
      asymCoinSh (⊥ : SimpleGraph V) p B R k ≤ asymConst p / 2 :=
  ⟨memSh_le ⊥ R p B hp0 (by linarith) k, gapSh_le ⊥ R p B k,
    predSh_le ⊥ R p B hp0.le (by linarith) k hα, asymSh_bot_le hp0 hp B R k,
    asymCoinSh_bot_le hp0 hp B R k⟩

/-- **Theorem 10, the last upper bound**: every shared system on a finite edgeless graph has
`σ ≤ Γ / 2`, without observation constraints or a budget. -/
theorem timeAsymmetry_le_half_of_edgeless {R : ℕ} {p : ℝ} {B : SignalBudget}
    {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : IsSharedSystem (⊥ : SimpleGraph V) R p B P π) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    timeAsymmetry P π ≤ asymConst p / 2 :=
  timeAsymmetry_le_half_of_isSharedSystem_bot h hp0 hp

/-- The bounds on edgeless graphs are not vacuous: when the budget allows a constant signal,
the class contains a system whose site maps reset with mean probability `1/2`, the value at
which `Γ min(r̄, 1 - r̄)` equals `Γ / 2`. -/
theorem edgeless_nonempty [Nonempty V] (R : ℕ) {p : ℝ} {B : SignalBudget} (hB : B 1 pointLaw)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ ρ : (V → Bool → Bool) → ℝ, IsLaw ρ ∧
      IsSharedSystem (⊥ : SimpleGraph V) R p B (mixKernel ρ p) uniformLaw ∧
      meanReset ρ = 1 / 2 :=
  ⟨_, isLaw_prodMapLaw fun _ => isLaw_halfReset, isSharedSystem_halfReset R hB hp0 hp1,
    meanReset_halfReset⟩

end Irrev.Share.Edge
