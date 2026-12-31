import MemoryProbeParityThin

/-! # The two successive limits of the chain game

Thinning is a finite mixture of deterministic observation maps. Incorporating
its masks into the reader gives monotonicity of the game in the pin rate β,
hence existence of the inner limit at every positive damage rate δ. Theorem 4
then follows in the ordinary iterated-limit sense from the uniform bounds.
-/

noncomputable section

namespace MemoryProbe.Parity.Chain

open Finset Filter Game
open scoped Topology

variable {l n : ℕ} (F : Family l)

/-- Encode any finite randomization by the finite index used in the game. -/
private theorem mix_lower {η δ β a : ℝ} {I : Type} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (r : I → Reader (Site l n) (Edge l n))
    (h : ∀ A : Attack (Site l n) (Edge l n), Legal δ A →
      a ≤ ∑ i, w i * meanPayoff F η β n (r i) A) :
    a ∈ achievable F η δ β := by
  let e := (Fintype.equivFin I).symm
  let R : Mixed l n := {
    count := Fintype.card I
    prob := fun i ↦ w (e i)
    nonneg := fun i ↦ hw (e i)
    norm := (e.sum_comp w).trans hs
    rule := fun i ↦ r (e i) }
  refine ⟨n, R, ?_⟩
  intro A hA
  exact (h A hA).trans_eq (e.sum_comp (fun i ↦ w i * meanPayoff F η β n (r i) A)).symm

theorem masked_mean (η β γ : ℝ) (R : Reader (Site l n) (Edge l n))
    (A : Attack (Site l n) (Edge l n)) :
    ∑ m, maskLaw γ m * meanPayoff F η β n (masked m R) A =
      meanPayoff F η (γ * β) n R A := by
  unfold meanPayoff
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [masked_payoff]

/-- Every guarantee at rate γβ is attainable at rate β, by first sampling the
old reader and then independently thinning its pin record. -/
theorem achievable_thin (η δ β : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    achievable F η δ (γ * β) ⊆ achievable F η δ β := by
  rintro a ⟨n, R, ha⟩
  let w := fun p : Fin R.count × (Site l n → Bool) ↦ R.prob p.1 * maskLaw γ p.2
  have hw (p) : 0 ≤ w p := mul_nonneg (R.nonneg _) (maskLaw_nonneg hγ _)
  have hs : ∑ i, w i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, ← mul_sum, maskLaw_sum, mul_one, R.norm]
  apply mix_lower F w hw hs (fun i ↦ masked i.2 (R.rule i.1))
  intro A hA
  rw [Fintype.sum_prod_type]
  simp only [w, mul_assoc, ← mul_sum, masked_mean]
  exact ha A hA

private theorem bounded {η δ β : ℝ} (hl : 3 ≤ l) (h₀ : 0 ≤ η) (h₁ : η < 1)
    (hd : 0 < δ) (hb : β ∈ Set.Ioc (0 : ℝ) 1) :
    BddAbove (achievable F η δ β) :=
  ⟨_, all_upper F h₀ h₁ hl hd hb.1.le hb.2 (c := 1) (Or.inl rfl)⟩

theorem value_mono {η δ : ℝ} (hl : 3 ≤ l) (h₀ : 0 ≤ η) (h₁ : η < 1) (hd : 0 < δ) :
    MonotoneOn (value F η δ) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have hh : a / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.1.le hb.1.le, (div_le_one hb.1).mpr hab⟩
  have hm := achievable_thin F η δ b hh
  rw [div_mul_cancel₀ _ hb.1.ne'] at hm
  exact csSup_le_csSup (bounded F hl h₀ h₁ hd hb) ⟨0, zero_achievable F _ _ _⟩ hm

/-- Pin limit at a fixed damage rate. -/
def pinLimit (η δ : ℝ) : ℝ := sInf (value F η δ '' Set.Ioc 0 1)

theorem tendsto_pins {η δ : ℝ} (hl : 3 ≤ l) (h₀ : 0 ≤ η) (h₁ : η < 1) (hd : 0 < δ) :
    Tendsto (value F η δ) (𝓝[>] 0) (𝓝 (pinLimit F η δ)) := by
  have hb : BddBelow (value F η δ '' Set.Ioc 0 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨β, hβ, rfl⟩
    exact le_csSup (bounded F hl h₀ h₁ hd hβ) (zero_achievable F _ _ _)
  have hn : (value F η δ '' Set.Ioc 0 1).Nonempty :=
    ⟨_, 1, ⟨one_pos, le_rfl⟩, rfl⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with β hβ
    exact ha.trans_le (csInf_le hb ⟨β, hβ, rfl⟩)
  · intro a ha
    obtain ⟨_, ⟨β, hβ, rfl⟩, h⟩ := exists_lt_of_csInf_lt hn ha
    filter_upwards [Ioc_mem_nhdsGT hβ.1] with t ht
    exact (value_mono F hl h₀ h₁ hd ⟨ht.1, ht.2.trans hβ.2⟩ hβ ht.2).trans_lt h

theorem tendsto_damage {η c : ℝ} (hl : 3 ≤ l) (h₀ : 0 ≤ η) (h₁ : η < 1)
    (h : Limit F η c) : Tendsto (pinLimit F η) (𝓝[>] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, he⟩ := h (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  obtain ⟨b, hb, hh⟩ := he δ hδ
  have ht := ((tendsto_pins F hl h₀ h₁ hδ.1).sub_const c).abs
  have hu : |pinLimit F η δ - c| ≤ ε / 2 := by
    apply le_of_tendsto ht
    filter_upwards [Ioc_mem_nhdsGT hb.1] with β hβ
    exact (hh β hβ).le
  rw [Real.dist_eq]
  exact hu.trans_lt (half_lt_self hε)

/-- The literal iterated limit on a fixed family. A zero sensor bias or an even
cycle length gives zero. Otherwise the gain is exactly one bit per site. -/
theorem theorem4_limits {η : ℝ} (hl : 3 ≤ l) (h₀ : 0 ≤ η) (h₁ : η < 1) :
    (∀ δ > 0, Tendsto (value F η δ) (𝓝[>] 0) (𝓝 (pinLimit F η δ))) ∧
    Tendsto (pinLimit F η) (𝓝[>] 0) (𝓝 (if η = 0 ∨ Even l then 0 else 1)) := by
  refine ⟨fun _ hδ ↦ tendsto_pins F hl h₀ h₁ hδ, tendsto_damage F hl h₀ h₁ ?_⟩
  split
  · exact limit_zero F h₀ h₁ hl (by assumption)
  · rename_i h
    push Not at h
    exact limit_one F (lt_of_le_of_ne h₀ h.1.symm) h₁ hl (Nat.not_even_iff_odd.mp h.2)

end MemoryProbe.Parity.Chain
