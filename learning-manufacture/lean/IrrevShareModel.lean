import IrrevCapQuant

/-!
# A common random signal in model (1)

The model of "When does shared randomness change what a graph can hide?", eq. (2): at each step
a discrete common signal `S` of law `w` is drawn together with the local seeds and the final
flips, all independent of one another and of the past, and

  `Z_i = f_i(x_{B_R(i)}, U_{B_R(i)}, S)`,  `Y_i = Z_i ⊕ E_i`.

Given `S = s` the transition is a kernel of model (1) of the base paper (`Upper.flipDyn` of a
`LocalDynamics`), so the transition of the shared model is the mixture
`P x y = ∑ s, w s * P_s x y` of kernels of model (1).

The signal takes values in `Fin N`. This loses nothing: the configurations and seeds are finite,
so for every site only finitely many rules `(x, u) ↦ f_i(x, u, s)` exist, and replacing `S` by
the rule it selects keeps the kernel while merging atoms, which can only lower every Rényi
entropy of the signal, its support and the information `-log` of its largest atom. A seed law
depending on `s` is also covered, by giving each value of the signal its own seeds.

## Definitions
* `SignalBudget`: a constraint on the law of the signal, for every finite alphabet size.
* `bitBudget b`: the law is the image of `⌊b⌋` fair bits, i.e. every atom is a multiple of
  `2^{-⌊b⌋}`; `renyiBudget β b`: `H_β(S) ≤ b`; `supportBudget m`: at most `m` values;
  `noBudget`: no constraint.
* `IsSharedSystem G R p B P π`: `P` is the kernel of the shared model at range `R` and flip rate
  `p` with a signal law allowed by `B`, and `π` is a stationary law of `P`.
* The four quantities of the paper on one graph, as for model (1) in `IrrevCapQuant`:
  `asymSh` (`Δ_k = 0`), `asymCoinSh` (coin records), `memSh` (coin records), `gapSh` (identical
  panels) and `predSh α` (the minimax risk with the panels).

## Main results
* `IsSharedSystem.row`: every kernel of the shared model is a Markov kernel.
* `IsSharedSystem.pos`: for `0 < p < 1` all its entries are positive.
* `isSharedSystem_of_isFlipSystem`: a system of model (1) is a shared system with a constant
  signal, under every budget that allows the one-point law (`bitBudget_one`,
  `renyiBudget_one`, `supportBudget_one`, `noBudget_one`).
-/

noncomputable section

namespace Irrev.Share

open Finset Irrev Irrev.Cap

open scoped ENNReal

/-- A constraint on the law of the common signal, given for every alphabet `Fin N`. -/
abbrev SignalBudget := ∀ N : ℕ, (Fin N → ℝ) → Prop

/-- The bit budget: the law of `S` is the image of `⌊b⌋` independent fair bits, so every atom is
a multiple of `2^{-⌊b⌋}`. -/
def bitBudget (b : ℝ) : SignalBudget :=
  fun _ w => ∀ s, ∃ j : ℕ, w s = j / (2 : ℝ) ^ ⌊b⌋₊

/-- The entropy budget of order `β`: `H_β(S) ≤ b` (Rényi entropy in bits). -/
def renyiBudget (β : ℝ≥0∞) (b : ℝ) : SignalBudget :=
  fun _ w => renyiEnt β w ≤ b

/-- The support budget: the signal takes at most `m` values with positive probability. -/
def supportBudget (m : ℕ) : SignalBudget :=
  fun _ w => #{s | w s ≠ 0} ≤ m

/-- No constraint on the signal. -/
def noBudget : SignalBudget := fun _ _ => True

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Systems of the shared model: `P` mixes, with the weights `w` of a signal law allowed by `B`,
kernels of model (1) at range `R` and flip rate `p`, and `π` is a stationary law of `P`. -/
def IsSharedSystem (G : SimpleGraph V) (R : ℕ) (p : ℝ) (B : SignalBudget)
    (P : Config V → Config V → ℝ) (π : Config V → ℝ) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℝ) (Pc : Fin N → Config V → Config V → ℝ),
    IsLaw w ∧ B N w ∧
    (∀ s, ∃ (S : LocalDynamics G R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      (Upper.flipDyn S p hp0 hp1).kernel = Pc s) ∧
    (∀ x y, P x y = ∑ s, w s * Pc s x y) ∧ IsStationary P π

variable {G : SimpleGraph V} {R : ℕ} {p : ℝ} {B : SignalBudget}
  {P : Config V → Config V → ℝ} {π : Config V → ℝ}

/-- Every kernel of the shared model is a Markov kernel. -/
theorem IsSharedSystem.row (h : IsSharedSystem G R p B P π) :
    (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1 := by
  obtain ⟨N, w, Pc, hw, -, hc, hP, -⟩ := h
  have hrow : ∀ s, (∀ x y, 0 ≤ Pc s x y) ∧ ∀ x, ∑ y, Pc s x y = 1 := by
    intro s
    obtain ⟨S, h0, h1, hS⟩ := hc s
    rw [← hS]
    exact ⟨(Upper.flipDyn S p h0 h1).kernel_nonneg, (Upper.flipDyn S p h0 h1).sum_kernel⟩
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [hP]
    exact sum_nonneg fun s _ => mul_nonneg (hw.nonneg s) ((hrow s).1 x y)
  · simp_rw [hP]
    rw [sum_comm]
    simp_rw [← mul_sum, (hrow _).2 x, mul_one]
    exact hw.sum_eq_one

/-- For `0 < p < 1` every entry of a kernel of the shared model is positive. -/
theorem IsSharedSystem.pos (h : IsSharedSystem G R p B P π) (hp0 : 0 < p) (hp1 : p < 1)
    (x y : Config V) : 0 < P x y := by
  obtain ⟨N, w, Pc, hw, -, hc, hP, -⟩ := h
  have hpos : ∀ s, 0 < Pc s x y := by
    intro s
    obtain ⟨S, h0, h1, hS⟩ := hc s
    rw [← hS]
    exact Upper.flipDyn_kernel_pos S hp0 hp1 x y
  obtain ⟨s, hs⟩ : ∃ s, 0 < w s := by
    by_contra hne
    push Not at hne
    have : ∑ s, w s ≤ 0 := sum_nonpos fun s _ => hne s
    linarith [hw.sum_eq_one]
  rw [hP]
  exact sum_pos' (fun t _ => mul_nonneg (hw.nonneg t) (hpos t).le)
    ⟨s, mem_univ s, mul_pos hs (hpos s)⟩

/-- The one-point law on `Fin 1`. -/
def pointLaw : Fin 1 → ℝ := fun _ => 1

theorem isLaw_pointLaw : IsLaw pointLaw where
  nonneg _ := zero_le_one
  sum_eq_one := by simp [pointLaw]

theorem bitBudget_one {b : ℝ} : bitBudget b 1 pointLaw :=
  fun _ => ⟨2 ^ ⌊b⌋₊, by simp [pointLaw]⟩

theorem supportBudget_one {m : ℕ} (hm : 1 ≤ m) : supportBudget m 1 pointLaw :=
  (card_le_univ _).trans (by simpa using hm)

theorem noBudget_one : noBudget 1 pointLaw := trivial

theorem renyiBudget_one {β : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b) : renyiBudget β b 1 pointLaw := by
  unfold renyiBudget renyiEnt
  split_ifs with h1 h2
  · have : maxAtom pointLaw = 1 := by
      unfold maxAtom pointLaw
      exact ciSup_const
    rw [this, Real.logb_one, neg_zero]
    exact hb
  · simp [shannon, pointLaw, hb]
  · simp [entSum, pointLaw, hb]

/-- A system of model (1) is a shared system with a constant signal. -/
theorem isSharedSystem_of_isFlipSystem (h : Upper.IsFlipSystem G R p P π)
    (hB : B 1 pointLaw) : IsSharedSystem G R p B P π := by
  obtain ⟨S, h0, h1, hS, hst⟩ := h
  refine ⟨1, pointLaw, fun _ => P, isLaw_pointLaw, hB, fun _ => ⟨S, h0, h1, hS⟩,
    fun x y => ?_, hst⟩
  simp [pointLaw]

/-! ## The four quantities on one graph -/

section Quantities

variable (G) (p) (R : ℕ) (k : ℕ) (B)

/-- `A_{R,k}(G)` under the budget `B`: the largest `σ` of a shared system with `Δ_k = 0`. -/
def asymSh : ℝ :=
  sSup {σ | ∃ P π, IsSharedSystem G R p B P π ∧ Upper.obsError k P π = 0 ∧
    timeAsymmetry P π = σ}

/-- The largest `σ` of a shared system with coin records at budget `k`. -/
def asymCoinSh : ℝ :=
  sSup {σ | ∃ P π, IsSharedSystem G R p B P π ∧ CoinRecords k P π ∧ timeAsymmetry P π = σ}

/-- `M_{R,k}(G)` under the budget `B`: the largest `I(X; Y) / n` of a shared system with coin
records at budget `k`. -/
def memSh : ℝ :=
  sSup {m₁ | ∃ P π, IsSharedSystem G R p B P π ∧ CoinRecords k P π ∧
    Upper.memoryRate P π = m₁}

/-- `D_{R,k}(G)` under the budget `B`: the largest gap in `H(Y | X) / n` between two shared
systems with identical panel data at budget `k`. -/
def gapSh : ℝ :=
  sSup {d | ∃ P₁ π₁ P₂ π₂, IsSharedSystem G R p B P₁ π₁ ∧ IsSharedSystem G R p B P₂ π₂ ∧
    localData k P₁ π₁ = localData k P₂ π₂ ∧ |entropyRate P₁ π₁ - entropyRate P₂ π₂| = d}

/-- `P_{α,R,k}(G)` under the budget `B`: the minimax risk (3) of the class of shared systems with
the panel data, as a real number. -/
def predSh (α : ℝ≥0∞) : ℝ := (predRisk α (IsSharedSystem G R p B) k).toReal

end Quantities

end Irrev.Share
