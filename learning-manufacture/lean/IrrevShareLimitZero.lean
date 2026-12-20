import IrrevShareLimitRenyi

/-!
# Entropy budgets that are eventually zero

"When does shared randomness change what a graph can hide?", Theorem 1, entries "eventually
zero" of the last row (prediction of order `1 < α ≤ ∞` under `H_β(S) ≤ b_k`): if `b_k = 0` for all
large `k`, the signal is eventually constant, the shared systems are the systems of model (1)
(`isFlipSystem_of_renyiBudget_zero`, by Lemma 9: `-log max_s w_s ≤ H_β(w) ≤ 0`), and every
quantity keeps its value in model (1). For prediction, the limit is `C_α θ(𝒢)` at every order
`0 < α ≤ ∞` and every `β > 0` (`theorem1_prediction_renyi_zero`).
-/

noncomputable section

namespace Irrev.Share.Limit

open Finset Filter Topology Real Irrev Irrev.Cap Irrev.Share.Mix
open scoped ENNReal

section OneGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ} {p : ℝ}
  {P : Config V → Config V → ℝ} {ρ : Config V → ℝ}

/-- A law with `H_β(w) ≤ 0` is a point mass. -/
theorem eq_point_of_renyiEnt_nonpos {N : ℕ} {w : Fin N → ℝ} (hw : IsLaw w) {β : ℝ≥0∞}
    (hβ : β ≠ 0) (h : renyiEnt β w ≤ 0) : ∃ s₀, w s₀ = 1 ∧ ∀ s, s ≠ s₀ → w s = 0 := by
  have := Predict.law_nonempty hw
  obtain ⟨s₀, hs₀⟩ := Predict.exists_iSup_eq w
  have hmax := (lemma9_maxAtom hw hβ h).1
  have hpos := maxAtom_pos hw
  have h1 : 1 ≤ maxAtom w := by
    by_contra hlt
    have := logb_neg (b := 2) (by norm_num) hpos (lt_of_not_ge hlt)
    linarith
  rw [maxAtom, hs₀] at h1
  have hs₀1 : w s₀ = 1 := le_antisymm (Predict.law_le_one hw s₀) h1
  refine ⟨s₀, hs₀1, fun s hs => ?_⟩
  have hpair : ∑ t ∈ {s₀, s}, w t ≤ ∑ t, w t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => hw.nonneg t
  rw [sum_pair (Ne.symm hs), hw.sum_eq_one, hs₀1] at hpair
  exact le_antisymm (by linarith) (hw.nonneg s)

/-- Under `H_β(S) ≤ 0` the shared systems are the systems of model (1). -/
theorem isFlipSystem_of_renyiBudget_zero {β : ℝ≥0∞} (hβ : β ≠ 0)
    (h : IsSharedSystem G R p (renyiBudget β 0) P ρ) : Upper.IsFlipSystem G R p P ρ := by
  obtain ⟨N, w, Pc, hw, hB, hc, hP, hρ⟩ := h
  obtain ⟨s₀, h1, h0⟩ := eq_point_of_renyiEnt_nonpos hw hβ hB
  obtain ⟨S, hp0, hp1, hS⟩ := hc s₀
  refine ⟨S, hp0, hp1, ?_, hρ⟩
  rw [hS]
  funext x y
  rw [hP, Fintype.sum_eq_single s₀ fun s hs => by rw [h0 s hs, zero_mul], h1, one_mul]

/-- Under `H_β(S) ≤ 0` the prediction risk is that of model (1). -/
theorem predSh_renyiBudget_zero {β : ℝ≥0∞} (hβ : β ≠ 0) {k : ℕ} {α : ℝ≥0∞} :
    predSh G p (renyiBudget β 0) R k α = predRK G p R k α := by
  unfold predSh predRK predRisk
  congr 1
  exact le_antisymm (minimaxRisk_mono fun s hs => isFlipSystem_of_renyiBudget_zero hβ hs)
    (minimaxRisk_mono fun s hs => isSharedSystem_of_isFlipSystem hs (renyiBudget_one le_rfl))

end OneGraph

section Limit

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj] {D : ℕ}
  {p : ℝ}

/-- **Theorem 1, last row, columns `H_β`, sufficiency of "eventually zero".** For a family of
graphs of maximum degree at most `D`, `0 < p < 1/2`, every order `0 < α ≤ ∞`, every `β > 0` and
`b_k = 0` for all large `k`: `sup_R limsup_k sup_G P_{α,R,k}(G) = C_α θ(𝒢)`, and the same with
`liminf`. -/
theorem theorem1_prediction_renyi_zero (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) {β : ℝ≥0∞} (hβ : β ≠ 0) {b : ℕ → ℝ}
    (hb : ∀ᶠ k in atTop, b k = 0) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        predSh (G i) p (renyiBudget β (b k)) R k α) atTop) (capAlpha α p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        predSh (G i) p (renyiBudget β (b k)) R k α) atTop) (capAlpha α p * theta G) := by
  obtain ⟨⟨l, hl, hlub⟩, -⟩ := Cap.theorem7_prediction hD hp0 hp hα
  have ht : ∀ R, Tendsto (fun k => familySup fun i =>
      predSh (G i) p (renyiBudget β (b k)) R k α) atTop (𝓝 (l R)) := fun R =>
    (hl R).congr' (hb.mono fun k hk => by
      simp only [hk, predSh_renyiBudget_zero hβ])
  have e1 : (fun R => limsup (fun k => familySup fun i =>
      predSh (G i) p (renyiBudget β (b k)) R k α) atTop) = l := funext fun R => (ht R).limsup_eq
  have e2 : (fun R => liminf (fun k => familySup fun i =>
      predSh (G i) p (renyiBudget β (b k)) R k α) atTop) = l := funext fun R => (ht R).liminf_eq
  rw [e1, e2]
  exact ⟨hlub, hlub⟩

end Limit

end Irrev.Share.Limit
