import IrrevShareThm10Limit
import IrrevCapExamples

/-!
# Theorem 10: the same zero fraction, two different arrows

"When does shared randomness change what a graph can hide?", section "The same zero fraction, two
different arrows":

> Let `𝒫` be the family of all paths and `ℰ` the family of all edgeless graphs. Both have
> `θ = 0`. Consider a sequence with `limsup_k b_k/k = ∞` in any column of Theorem 1.
>
> **Theorem 10.** The separate optima in (limits) are as follows, also with coin records for time
> asymmetry and all movable records for prediction.
>
> | Family          | `mem` | `amb` | `risk_α` | `arr` |
> |-----------------|-------|-------|----------|-------|
> | Paths           | `C₁`  | `C₁`  | `C_α`    | `Γ`   |
> | Edgeless graphs | `C₁`  | `C₁`  | `C_α`    | `Γ/2` |

The family of all paths is `m ↦ pathGraph (m + 1)` and the family of all edgeless graphs is
`m ↦ ⊥` on `Fin (m + 1)`, `m ∈ ℕ` (one labelled graph of each size, as in
`Cap.theorem7_pathGraph`). For edgeless graphs the statements of `IrrevShareThm10Limit` hold more
generally for every family of edgeless graphs, on any vertex types, containing a graph of each
size. Each optimum follows convention (limits), `sup_R limsup_k sup_{G ∈ 𝒢} F_{R,k}(G)`, stated
with `IsLUB`. Time asymmetry is given with `Δ_k = 0` (`asymSh`) and with coin records
(`asymCoinSh`); prediction uses the panels (`predSh`, the minimax risk (3)), at every order
`0 < α ≤ ∞`.

The proof combines the upper bounds of `IrrevShareEdgeMain` (paths have maximum degree `2`, so
`k ≥ 3^R` eventually), the constructions of `IrrevShareMask` (one edge per pair on paths at range
one, half reset on edgeless graphs, the shift rule for the other three optima, with the entropy
gap and the prediction risk of `IrrevShareThm10Shift`), and the order of limits of
`IrrevShareThm10Limit`: `c` large, then `k` large along the budget subsequence, then `ε → 0` and
`c → ∞`.

## Main results
* `frequently_path`: along the budget, `asymCoinSh` and `asymSh` of some path come within any
  `δ > 0` of `Γ` at range one.
* `theorem10_paths`, `theorem10_edgeless`: the two rows of the table, under any budgets that allow
  a constant signal and supply `Lk` fair bits for infinitely many `k`, for every `L`.
* `theorem10_bits`: the table for the bit budget `b_k` with `limsup_k b_k/k = ∞`.
* `theorem10_entropy`: the table for the entropy budget `H_β(S) ≤ b_k`, every order
  `0 < β ≤ ∞`, with `b_k ≥ 0` and `limsup_k b_k/k = ∞`.
* `theorem10_bits_sq`: the hypotheses are satisfiable (`b_k = k²`).
-/

noncomputable section

open Finset Filter Topology
open scoped ENNReal

namespace Irrev.Share.Thm10

open Irrev Irrev.Cap Irrev.Network Irrev.Share.Mask

variable {Bk : ℕ → SignalBudget}

/-- **One edge per pair, along the budget.** For budgets supplying `Lk` fair bits infinitely
often and every `δ > 0`: for infinitely many `k` some path has `asymCoinSh ≥ Γ - δ` and
`asymSh ≥ Γ - δ` at range one under the budget `B_k`. -/
theorem frequently_path (hB : ∀ L : ℕ, ∃ᶠ k in atTop, AllowsBits (Bk k) (L * k)) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ k in atTop, ∃ j : ℕ,
      Upper.asymConst p - δ ≤ asymCoinSh (SimpleGraph.pathGraph (j + 1)) p (Bk k) 1 k ∧
      Upper.asymConst p - δ ≤ asymSh (SimpleGraph.pathGraph (j + 1)) p (Bk k) 1 k := by
  set ℓ := Upper.logOdds p
  obtain ⟨c, -, hc1, herr⟩ := exists_regime ℓ hδ 0
  refine (hB (widthRatio c)).mp ((eventually_ge_atTop 1).mono fun k hk hA => ?_)
  have hck : 0 < c * k := Nat.mul_pos hc1 hk
  have hdk : ∑ j ∈ Icc 1 k, (c * k * 2).choose j < 2 ^ (widthRatio c * k) := by
    rw [mul_comm (c * k) 2]
    exact sum_choose_lt_widthRatio hc1 hk
  have h1 := le_asymCoinSh_path hck hdk hp0 hp
  have h2 := le_asymSh_path hck hdk hp0 hp
  have m1 := asymCoinSh_mono (G := SimpleGraph.pathGraph (c * k * 2)) (R := 1) (k := k) hp0 hp
    bitBudget_one hA
  have m2 := asymSh_mono (G := SimpleGraph.pathGraph (c * k * 2)) (R := 1) (k := k) hp0 hp
    bitBudget_one hA
  have he : ((widthRatio c * k : ℕ) : ℝ) / ((c * k * 2 : ℕ) : ℝ) +
      ℓ * √(((widthRatio c * k : ℕ) : ℝ) * Real.log 2 / (2 * ((c * k * 2 : ℕ) : ℝ))) =
      errAt ℓ ((widthRatio c : ℝ) / c) := by
    have e1 : ((c * k * 2 : ℕ) : ℝ) = 2 * ((c * k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e1, ratio_eq hc1 hk, sqrtArg_eq hc1 hk, errAt]
  have g1 : Upper.asymConst p - δ ≤
      asymCoinSh (SimpleGraph.pathGraph (c * k * 2)) p (Bk k) 1 k := by linarith
  have g2 : Upper.asymConst p - δ ≤
      asymSh (SimpleGraph.pathGraph (c * k * 2)) p (Bk k) 1 k := by linarith
  obtain ⟨j, hj⟩ : ∃ j, c * k * 2 = j + 1 := ⟨c * k * 2 - 1, by omega⟩
  rw [hj] at g1 g2
  exact ⟨j, g1, g2⟩

/-- Every positive size is the size of `Fin (m + 1)` for some `m`. -/
theorem card_fin_succ_eq (n : ℕ) (hn : 0 < n) : ∃ m : ℕ, Fintype.card (Fin (m + 1)) = n :=
  ⟨n - 1, by rw [Fintype.card_fin]; omega⟩

/-- **Theorem 10, paths.** For `0 < p ≤ 1/2` and budgets that allow a constant signal and supply
`Lk` fair bits for infinitely many `k` (for every `L`), on the family of all paths the values of
(limits) are `M = C₁`, `D = C₁`, `P_α = C_α` (every order `0 < α ≤ ∞`), and `A = Γ` with
`Δ_k = 0` and with coin records. -/
theorem theorem10_paths (hB1 : ∀ k, Bk k 1 pointLaw)
    (hB : ∀ L : ℕ, ∃ᶠ k in atTop, AllowsBits (Bk k) (L * k)) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        memSh (SimpleGraph.pathGraph (m + 1)) p (Bk k) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        gapSh (SimpleGraph.pathGraph (m + 1)) p (Bk k) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        predSh (SimpleGraph.pathGraph (m + 1)) p (Bk k) R k α) atTop) (capAlpha α p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymSh (SimpleGraph.pathGraph (m + 1)) p (Bk k) R k) atTop) (Upper.asymConst p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymCoinSh (SimpleGraph.pathGraph (m + 1)) p (Bk k) R k) atTop) (Upper.asymConst p) := by
  obtain ⟨hM, hD, hP⟩ := theorem10_common (V := fun m : ℕ => Fin (m + 1))
    (fun m => SimpleGraph.pathGraph (m + 1)) card_fin_succ_eq hB1 hB hp0 hp hα
  have hΓ : 0 ≤ Upper.asymConst p := Upper.asymConst_nonneg hp0 hp
  have hdeg : ∀ m : ℕ, MaxDegreeLE (SimpleGraph.pathGraph (m + 1)) 2 := fun m v =>
    pathGraph_degree_le (m + 1) v
  have hk3 : ∀ R k : ℕ, 3 ^ R ≤ k → (2 + 1) ^ R ≤ k := fun R k hk => by simpa using hk
  refine ⟨hM, hD, hP, isLUB_limsup (M := Real.logb 2 (1 / p))
      (fun R k => familySup_nonneg fun m => asymSh_nonneg hp0 hp (hB1 k))
      (fun R k => familySup_le (logb_one_div_nonneg hp0 hp) fun m => asymSh_le_logb hp0 hp)
      (fun R => (eventually_ge_atTop (3 ^ R)).mono fun k hk => familySup_le hΓ fun m =>
        (Edge.sharedSh_le _ (hdeg m) (hk3 R k hk) hp0 hp (Bk k) one_ne_zero).2.2.2.1)
      1 fun δ hδ => ?_,
    isLUB_limsup (M := Real.logb 2 (1 / p))
      (fun R k => familySup_nonneg fun m => asymCoinSh_nonneg hp0 hp (hB1 k))
      (fun R k => familySup_le (logb_one_div_nonneg hp0 hp) fun m => asymCoinSh_le_logb hp0 hp)
      (fun R => (eventually_ge_atTop (3 ^ R)).mono fun k hk => familySup_le hΓ fun m =>
        (Edge.sharedSh_le _ (hdeg m) (hk3 R k hk) hp0 hp (Bk k) one_ne_zero).2.2.2.2)
      1 fun δ hδ => ?_⟩
  · refine (frequently_path hB hp0 hp hδ).mono fun k ⟨j, _, h⟩ => ?_
    exact h.trans (le_familySup (fun m => asymSh_le_logb (G := SimpleGraph.pathGraph (m + 1))
      (B := Bk k) (R := 1) (k := k) hp0 hp) j)
  · refine (frequently_path hB hp0 hp hδ).mono fun k ⟨j, h, _⟩ => ?_
    exact h.trans (le_familySup (fun m => asymCoinSh_le_logb (G := SimpleGraph.pathGraph (m + 1))
      (B := Bk k) (R := 1) (k := k) hp0 hp) j)

/-- **Theorem 10, edgeless graphs.** For `0 < p ≤ 1/2` and budgets that allow a constant signal
and supply `Lk` fair bits for infinitely many `k` (for every `L`), on the family of all edgeless
graphs the values of (limits) are `M = C₁`, `D = C₁`, `P_α = C_α` (every order `0 < α ≤ ∞`), and
`A = Γ/2` with `Δ_k = 0` and with coin records. -/
theorem theorem10_edgeless (hB1 : ∀ k, Bk k 1 pointLaw)
    (hB : ∀ L : ℕ, ∃ᶠ k in atTop, AllowsBits (Bk k) (L * k)) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        memSh (⊥ : SimpleGraph (Fin (m + 1))) p (Bk k) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        gapSh (⊥ : SimpleGraph (Fin (m + 1))) p (Bk k) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        predSh (⊥ : SimpleGraph (Fin (m + 1))) p (Bk k) R k α) atTop) (capAlpha α p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymSh (⊥ : SimpleGraph (Fin (m + 1))) p (Bk k) R k) atTop) (Upper.asymConst p / 2) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymCoinSh (⊥ : SimpleGraph (Fin (m + 1))) p (Bk k) R k) atTop)
        (Upper.asymConst p / 2) := by
  obtain ⟨hM, hD, hP⟩ := theorem10_common (V := fun m : ℕ => Fin (m + 1))
    (fun m => (⊥ : SimpleGraph (Fin (m + 1)))) card_fin_succ_eq hB1 hB hp0 hp hα
  obtain ⟨hA, hC⟩ := theorem10_edgeless_asym (V := fun m : ℕ => Fin (m + 1)) card_fin_succ_eq
    hB1 hB hp0 hp
  exact ⟨hM, hD, hP, hA, hC⟩

/-- **Theorem 10 for the bit budget.** If `limsup_k b_k / k = ∞` and `0 < p ≤ 1/2`, then under the
bit budget `b_k` both rows of the table hold: on paths `M = D = C₁`, `P_α = C_α` and `A = Γ`; on
edgeless graphs `M = D = C₁`, `P_α = C_α` and `A = Γ/2` (time asymmetry with `Δ_k = 0` and with
coin records, prediction at every order `0 < α ≤ ∞`). -/
theorem theorem10_bits {b : ℕ → ℝ} (hb : UnboundedRate b) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) :
    (IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        memSh (SimpleGraph.pathGraph (m + 1)) p (bitBudget (b k)) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        gapSh (SimpleGraph.pathGraph (m + 1)) p (bitBudget (b k)) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        predSh (SimpleGraph.pathGraph (m + 1)) p (bitBudget (b k)) R k α) atTop)
        (capAlpha α p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymSh (SimpleGraph.pathGraph (m + 1)) p (bitBudget (b k)) R k) atTop)
        (Upper.asymConst p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymCoinSh (SimpleGraph.pathGraph (m + 1)) p (bitBudget (b k)) R k) atTop)
        (Upper.asymConst p)) ∧
    (IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        memSh (⊥ : SimpleGraph (Fin (m + 1))) p (bitBudget (b k)) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        gapSh (⊥ : SimpleGraph (Fin (m + 1))) p (bitBudget (b k)) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        predSh (⊥ : SimpleGraph (Fin (m + 1))) p (bitBudget (b k)) R k α) atTop)
        (capAlpha α p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymSh (⊥ : SimpleGraph (Fin (m + 1))) p (bitBudget (b k)) R k) atTop)
        (Upper.asymConst p / 2) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymCoinSh (⊥ : SimpleGraph (Fin (m + 1))) p (bitBudget (b k)) R k) atTop)
        (Upper.asymConst p / 2)) :=
  ⟨theorem10_paths (fun _ => bitBudget_one) (allowsBits_bitBudget hb) hp0 hp hα,
    theorem10_edgeless (fun _ => bitBudget_one) (allowsBits_bitBudget hb) hp0 hp hα⟩

/-- **Theorem 10 for the entropy budgets.** If `b_k ≥ 0`, `limsup_k b_k / k = ∞` and
`0 < p ≤ 1/2`, then under the entropy budget `H_β(S) ≤ b_k` of any order `0 < β ≤ ∞` both rows of
the table hold, as for the bit budget. -/
theorem theorem10_entropy {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k) (hb : UnboundedRate b) {β : ℝ≥0∞}
    (hβ : β ≠ 0) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) :
    (IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        memSh (SimpleGraph.pathGraph (m + 1)) p (renyiBudget β (b k)) R k) atTop)
        (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        gapSh (SimpleGraph.pathGraph (m + 1)) p (renyiBudget β (b k)) R k) atTop)
        (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        predSh (SimpleGraph.pathGraph (m + 1)) p (renyiBudget β (b k)) R k α) atTop)
        (capAlpha α p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymSh (SimpleGraph.pathGraph (m + 1)) p (renyiBudget β (b k)) R k) atTop)
        (Upper.asymConst p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymCoinSh (SimpleGraph.pathGraph (m + 1)) p (renyiBudget β (b k)) R k) atTop)
        (Upper.asymConst p)) ∧
    (IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        memSh (⊥ : SimpleGraph (Fin (m + 1))) p (renyiBudget β (b k)) R k) atTop)
        (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        gapSh (⊥ : SimpleGraph (Fin (m + 1))) p (renyiBudget β (b k)) R k) atTop)
        (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        predSh (⊥ : SimpleGraph (Fin (m + 1))) p (renyiBudget β (b k)) R k α) atTop)
        (capAlpha α p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymSh (⊥ : SimpleGraph (Fin (m + 1))) p (renyiBudget β (b k)) R k) atTop)
        (Upper.asymConst p / 2) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun m : ℕ =>
        asymCoinSh (⊥ : SimpleGraph (Fin (m + 1))) p (renyiBudget β (b k)) R k) atTop)
        (Upper.asymConst p / 2)) :=
  ⟨theorem10_paths (fun k => renyiBudget_one (hb0 k)) (allowsBits_renyiBudget hb hβ) hp0 hp hα,
    theorem10_edgeless (fun k => renyiBudget_one (hb0 k)) (allowsBits_renyiBudget hb hβ) hp0 hp
      hα⟩

/-- The hypotheses of Theorem 10 are satisfiable: `b_k = k²` fair bits per step. -/
theorem theorem10_bits_sq {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    IsLUB (Set.range fun R => limsup (fun k : ℕ => familySup fun m : ℕ =>
        asymSh (SimpleGraph.pathGraph (m + 1)) p (bitBudget ((k : ℝ) ^ 2)) R k) atTop)
        (Upper.asymConst p) ∧
      IsLUB (Set.range fun R => limsup (fun k : ℕ => familySup fun m : ℕ =>
        asymSh (⊥ : SimpleGraph (Fin (m + 1))) p (bitBudget ((k : ℝ) ^ 2)) R k) atTop)
        (Upper.asymConst p / 2) :=
  ⟨(theorem10_bits unboundedRate_sq hp0 hp one_ne_zero).1.2.2.2.1,
    (theorem10_bits unboundedRate_sq hp0 hp one_ne_zero).2.2.2.2.1⟩

end Irrev.Share.Thm10
