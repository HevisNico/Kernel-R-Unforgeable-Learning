import IrrevCapPredSensor

/-! # Upper bounds on the prediction risk from one predictor

The risk (3) is bounded above by the worst-case cost of any single predictor that returns a law
on the data of every system of the class (`minimaxRisk_le_of_isLaw_on`, `predRisk_le_of_predictor`,
`sensorRisk_le_of_predictor`, `sensorRiskAt_le_of_predictor`), and the risk grows with the class
(`minimaxRisk_mono`). For positive predictors the divergences `D_α` are the usual real
formulas (`renyiDiv_ofReal_eq`, `renyiDiv_one_eq`, `renyiDiv_top_le`), and the capacities `C_α`
are the usual binary formulas (`capAlpha_ofReal_eq`, with `capAlpha_one` and `capAlpha_top`).
These are the forms in which the matching upper bound `D_α(P_x ‖ Q_x) ≤ C_α |M|` of the section
"Upper bounds from one missing region" is stated for real-valued divergences.
-/

noncomputable section

namespace Irrev.Cap

open Finset Predict
open scoped ENNReal

section Formulas

variable {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ}

/-- For a positive predictor, `D_α` with `α ∈ (0, 1) ∪ (1, ∞)` is
`(α - 1)⁻¹ log₂ ∑_y μ(y)^α ν(y)^{1-α}`. -/
theorem renyiDiv_ofReal_eq (hμ : IsLaw μ) (hν : ∀ y, 0 < ν y) {a : ℝ} (ha : 0 < a)
    (h1 : a ≠ 1) :
    renyiDiv (ENNReal.ofReal a) μ ν =
      ENNReal.ofReal (Real.logb 2 (∑ y, μ y ^ a * ν y ^ (1 - a)) / (a - 1)) := by
  rw [renyiDiv_eq_ofReal hμ (fun y => (hν y).le) (fun y _ => hν y), renyiDivReal_ofReal ha h1,
    powSum, div_eq_inv_mul]

/-- For a positive predictor, `D_1` is the Kullback-Leibler divergence in bits. -/
theorem renyiDiv_one_eq (hμ : IsLaw μ) (hν : ∀ y, 0 < ν y) :
    renyiDiv 1 μ ν = ENNReal.ofReal (∑ y, μ y * Real.logb 2 (μ y / ν y)) := by
  rw [renyiDiv_eq_ofReal hμ (fun y => (hν y).le) (fun y _ => hν y), renyiDivReal_one]

/-- For a positive predictor, `D_∞ ≤ c` as soon as `log₂ (μ(y) / ν(y)) ≤ c` for every `y`. -/
theorem renyiDiv_top_le (hμ : IsLaw μ) (hν : ∀ y, 0 < ν y) {c : ℝ}
    (h : ∀ y, Real.logb 2 (μ y / ν y) ≤ c) : renyiDiv ⊤ μ ν ≤ ENNReal.ofReal c := by
  have := law_nonempty hμ
  rw [renyiDiv_eq_ofReal hμ (fun y => (hν y).le) (fun y _ => hν y), renyiDivReal_top]
  obtain ⟨y, hy⟩ := exists_iSup_eq fun z => μ z / ν z
  rw [hy]
  exact ENNReal.ofReal_le_ofReal (h y)

/-- `C_α = 1 - (1 - α)⁻¹ log₂ (p^α + (1 - p)^α)` for `α ∈ (0, 1) ∪ (1, ∞)`. -/
theorem capAlpha_ofReal_eq {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) (p : ℝ) :
    capAlpha (ENNReal.ofReal a) p = 1 - Real.logb 2 (p ^ a + (1 - p) ^ a) / (1 - a) := by
  rw [capAlpha, renyiEnt_ofReal_bitLaw ha h1, add_comm ((1 - p) ^ a), div_eq_inv_mul]

end Formulas

section Risk

/-- A predictor that returns a law on the data of every member of the class, with worst-case
cost `c`, bounds the risk by `c / n` (it is completed by the uniform law elsewhere). -/
theorem minimaxRisk_le_of_isLaw_on {S X D Ω : Type*} [Fintype Ω] [Nonempty Ω] {α : ℝ≥0∞}
    {n : ℕ} {C : S → Prop} {ker : S → X → Ω → ℝ} {obs : S → D} (pred : D → X → Ω → ℝ)
    {c : ℝ≥0∞}
    (h : ∀ s, C s → ∀ x, IsLaw (pred (obs s) x) ∧ renyiDiv α (ker s x) (pred (obs s) x) ≤ c) :
    minimaxRisk α n C ker obs ≤ c / n := by
  classical
  refine minimaxRisk_le (fun d x => if IsLaw (pred d x) then pred d x else unifLaw Ω)
    (fun d x => ?_) (fun s hs x => ?_)
  · split_ifs with hl
    · exact hl
    · exact unifLaw_isLaw
  · simp only [(h s hs x).1, ↓reduceIte]
    exact (h s hs x).2

/-- **Upper bounds with the panel data.** -/
theorem predRisk_le_of_predictor {V : Type*} [Fintype V] [DecidableEq V] {α : ℝ≥0∞}
    {C : SystemClass V} {k : ℕ} (pred : LocalData V → Config V → Config V → ℝ) {c : ℝ≥0∞}
    (h : ∀ P π, C P π → ∀ x, IsLaw (pred (localData k P π) x) ∧
      renyiDiv α (P x) (pred (localData k P π) x) ≤ c) :
    predRisk α C k ≤ c / Fintype.card V :=
  minimaxRisk_le_of_isLaw_on pred fun s hs x => h s.1 s.2 hs x

/-- **Upper bounds with all movable-sensor laws.** -/
theorem sensorRisk_le_of_predictor {V : Type} [Fintype V] [DecidableEq V] {α : ℝ≥0∞}
    {C : (Observer.Cfg V → Observer.Cfg V → ℝ) → Prop} {k : ℕ}
    (pred : ((E : SensorExp V k) → E.Out → ℝ) → Observer.Cfg V → Observer.Cfg V → ℝ)
    {c : ℝ≥0∞}
    (h : ∀ P, C P → ∀ x, IsLaw (pred (sensorData k P) x) ∧
      renyiDiv α (P x) (pred (sensorData k P) x) ≤ c) :
    sensorRisk α C k ≤ c / Fintype.card V :=
  minimaxRisk_le_of_isLaw_on pred h

/-- **Upper bounds with all movable-sensor laws of the stationary movie.** -/
theorem sensorRiskAt_le_of_predictor {V : Type} [Fintype V] [DecidableEq V] {α : ℝ≥0∞}
    {C : (Observer.Cfg V → Observer.Cfg V → ℝ) → (Observer.Cfg V → ℝ) → Prop} {k : ℕ}
    (pred : ((E : SensorExp V k) → E.Out → ℝ) → Observer.Cfg V → Observer.Cfg V → ℝ)
    {c : ℝ≥0∞}
    (h : ∀ P π, C P π → ∀ x, IsLaw (pred (sensorDataAt k P π) x) ∧
      renyiDiv α (P x) (pred (sensorDataAt k P π) x) ≤ c) :
    sensorRiskAt α C k ≤ c / Fintype.card V :=
  minimaxRisk_le_of_isLaw_on pred fun s hs x => h s.1 s.2 hs x

/-- The risk grows with the class. -/
theorem minimaxRisk_mono {S X D Ω : Type*} [Fintype Ω] {α : ℝ≥0∞} {n : ℕ} {C C' : S → Prop}
    {ker : S → X → Ω → ℝ} {obs : S → D} (h : ∀ s, C s → C' s) :
    minimaxRisk α n C ker obs ≤ minimaxRisk α n C' ker obs :=
  iInf_mono fun _ => iSup_le fun s => le_iSup_of_le (⟨s.1, h _ s.2⟩ : {s // C' s}) le_rfl

/-- The uniform predictor: the risk of a class of kernels with law outputs is at most
`log₂ |Config V| / n = 1` minus the least output entropy per site. -/
theorem predRisk_le_unif {V : Type*} [Fintype V] [DecidableEq V] {α : ℝ≥0∞} (hα : α ≠ 0)
    {C : SystemClass V} {k : ℕ} {h₀ : ℝ}
    (h : ∀ P π, C P π → ∀ x, IsLaw (P x) ∧ h₀ ≤ renyiEnt α (P x)) :
    predRisk α C k ≤ ENNReal.ofReal (Fintype.card V - h₀) / Fintype.card V := by
  refine predRisk_le_of_predictor (fun _ _ => unifLaw (Config V)) fun P π hP x => ?_
  refine ⟨unifLaw_isLaw, ?_⟩
  rw [renyiDiv_unifLaw (h P π hP x).1 hα, logb_card_config]
  exact ENNReal.ofReal_le_ofReal (by linarith [(h P π hP x).2])

end Risk

end Irrev.Cap
