import MemoryProbeParityLower

/-! # The two orders of uniformity in Theorem 4

The lower strategy selects a finite chain before choosing the damage ceiling.
It works for every pin rate because its reader ignores the pin record. The upper
strategy, at each positive damage rate, works simultaneously for *all* chain
lengths as the pin rate falls. At zero bias and on even cycles a uniform prediction
gives zero and the upper strategy can use the sharper control bound.
-/

noncomputable section

namespace MemoryProbe.Parity.Chain

open Finset Filter Real
open scoped Topology

variable {l : ℕ}

/-- The finite odd-cycle strategy works for all sufficiently small damage rates
and has expected score above 1−ε at every site. A report replacement rule can
depend on the entire hidden assignment. Every allowed output must equal its input. -/
theorem one_bit_lower {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) (hl : Odd l)
    (ports : ℕ → Ports l) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (d : ℝ), 0 < d ∧ ∀ δ ∈ Set.Ioo 0 d,
      (∀ w w' : Edge l n → State,
        #(univ.filter fun e ↦ w e ≠ w' e) ≤ ⌊δ * Fintype.card (Site l n)⌋₊ → w = w') ∧
      ∀ (v : Site l n) (rev : Edge l n → Bool) (b : Fin n → Bool),
        1 - ε < honestGain (ports n) η v rev b (interior h₀ h₁ hl n) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((gain_tendsto_one h₀ h₁ l).eventually (lt_mem_nhds (show 1 - ε < 1 by linarith)))
  have hcard : (0 : ℝ) < Fintype.card (Site l n) := by
    let : Nonempty (Fin l) := ⟨(ports n).left 0⟩
    exact_mod_cast Fintype.card_pos
  refine ⟨n, 1 / Fintype.card (Site l n), by positivity, ?_⟩
  intro δ hδ
  refine ⟨no_edits ((lt_div_iff₀ hcard).mp hδ.2), ?_⟩
  intro v rev b
  rw [honestGain_eq (ports n) h₀ h₁ hl]
  exact hn (n + 1) (Nat.le_succ n)

/-- At each δ > 0 there is one pin threshold, independent of chain length,
orientation, site and prediction rule. The same cut works for all β below it. -/
theorem uniform_cut_upper {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η < 1) (hl : 3 ≤ l)
    (ports : ℕ → Ports l) (c : ℝ) (hc : c = 1 ∨ (c = 0 ∧ (η = 0 ∨ Even l)))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ β ∈ Set.Ioo 0 b, ∀ n : ℕ,
      #(cut (ports n) n δ) ≤ ⌊δ * Fintype.card (Site l n)⌋₊ ∧
      ∀ (rev : Edge l n → Bool) (v : Site l n)
        (r : Data (Site l n) {e // e ∉ cut (ports n) n δ} → Prediction),
        let t := retained (ports n) hl δ rev
        siteGain t.src t.dst η β v r < c + ε := by
  let K : ℝ := ((width δ * l : ℕ) : ℝ)
  have hk : 0 < K := by
    unfold K
    have := width_pos hδ
    have : 0 < l := by omega
    positivity
  have hc' : 0 < 2 - c := by rcases hc with rfl | ⟨rfl, _⟩ <;> norm_num
  refine ⟨min 1 (ε / ((2 - c) * K)), by positivity, ?_⟩
  intro β hβ n
  obtain ⟨hb1, hsmall⟩ := lt_min_iff.mp hβ.2
  refine ⟨cut_legal (ports n) hl n hδ, ?_⟩
  intro rev v r
  refine (cut_upper h₀ h₁.le hβ.1.le hb1.le hδ (retained (ports n) hl δ rev) v r c hc).trans_lt ?_
  apply add_lt_add_right
  change (2 - c) * (K * β) < ε
  rw [← mul_assoc, mul_comm]
  exact (lt_div_iff₀ (mul_pos hc' hk)).mp hsmall

/-- Ignoring all observations gives a pointwise guarantee at zero. -/
def uniformPrediction : Prediction where
  q _ := 1 / 4
  pos _ := by norm_num
  total := by simp

theorem uniform_gain (p : State → ℝ) : gain p uniformPrediction = 0 := by
  simp [gain, uniformPrediction]

end MemoryProbe.Parity.Chain
