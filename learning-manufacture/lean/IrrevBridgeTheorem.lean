import IrrevBridgeRate
import IrrevBridgeArrow

/-! # The converse of the bridge paper

Headline statements of the formalized converse of `bridge.tex` ("The cost of hidden memory on
graphs"), Theorem 1 and eq. (bridge). For a family `𝒢` of finite graphs of maximum degree at most
`D`, given as `G i : SimpleGraph (V i)`, a flip rate `0 < p < 1/2` and a deadline `T ≥ 1`, with
`p_T = (1 - (1 - 2p)^T)/2` (`ptime p T`), `h` the binary entropy in bits (`binEntBits`),
`θ = θ(𝒢)` of eq. (theta) (`theta G`) and `Γ = (1/2 - p) log((1-p)/p)` (`Upper.asymConst p`):

* `theorem1_converse`: for both preparation budgets and at vanishing error, the largest rate of
  the closed region at budget `b` is at most `F_{θ,T}(b)` (eq. (headline) with `b_eff = b`), and
  `C_T ≤ θ [1 - h(p_T)]`; at fixed error `ε < 1` the weak form `ρ_max (1 - ε) ≤ F_{θ,T}(b)`.
* `bridge_converse`: eq. (bridge) as far as proved,
  `C_T ≤ θ [1 - h(p_T)]` and `σ̄ = Γ θ`, where `σ̄` is the largest limiting stationary arrow
  under (privacy); `bridge_converse_div` in the paper's division form
  `C_T / (1 - h(p_T)) ≤ θ = σ̄ / Γ`.
* `storageCap_one_le_memBar`: at `T = 1` the storage capacity is at most the maximal hidden
  one-step mutual information per site of the capacity theorem (`M̄ = C₁ θ`).
* Non-vacuity: on the family of paths (`θ = 0`), rate `0` is achievable with zero cost and zero
  error (`achievable_pathGraph`), and `C_T = 0`, `ρ_max = 0`, `σ̄ = 0` (`bridge_pathGraph`).

The achievability side of Theorem 1 (channel coding with the masked construction) is not
formalized: the equality `C_T = θ [1 - h(p_T)]` is proved only as an upper bound.
-/

noncomputable section

namespace Irrev.Bridge

open Finset Filter Topology Real Irrev Irrev.Cap

/-- `1 - h(p_T) > 0` for `p < 1/2`. -/
theorem one_sub_binEntBits_ptime_pos {p : ℝ} (hp : p < 1 / 2) (T : ℕ) :
    0 < 1 - Upper.binEntBits (ptime p T) := by
  have hr : 0 < (1 - 2 * p) ^ T := pow_pos (by linarith) T
  have hne : ptime p T ≠ 2⁻¹ := by
    unfold ptime
    intro h
    linarith
  have h1 : Real.binEntropy (ptime p T) < Real.log 2 := Real.binEntropy_lt_log_two.2 hne
  unfold Upper.binEntBits
  rw [sub_pos, div_lt_one (Real.log_pos one_lt_two)]
  exact h1

section Family

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj] {D : ℕ} {p : ℝ} {T : ℕ}

/-- **Theorem 1, converse.** For both preparation budgets (average and pointwise): at vanishing
error the largest rate of the closed region at budget `b` is at most `F_{θ,T}(b)`; at fixed error
`ε < 1` the weak form `ρ_max (1 - ε) ≤ F_{θ,T}(b)` holds; and the capacity without a preparation
constraint satisfies `C_T ≤ θ [1 - h(p_T)]`. -/
theorem theorem1_converse (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) :
    (∀ (c : PrepCost) (b : ℝ), rateMax G p T c 0 b ≤ curveF p (theta G) T b) ∧
      (∀ (c : PrepCost) (ε b : ℝ), ε < 1 →
        rateMax G p T c ε b * (1 - ε) ≤ curveF p (theta G) T b) ∧
      storageCap G p T ≤ (1 - Upper.binEntBits (ptime p T)) * theta G :=
  ⟨fun c b => rateMax_le hD hp0 hp hT c b, fun c _ b hε => rateMax_mul_le hD hp0 hp hT c hε b,
    storageCap_le hD hp0 hp hT⟩

/-- **Eq. (bridge), as far as proved**: the storage capacity is at most `θ [1 - h(p_T)]` and the
largest limiting stationary arrow under (privacy) equals `Γ θ`. -/
theorem bridge_converse (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) :
    storageCap G p T ≤ (1 - Upper.binEntBits (ptime p T)) * theta G ∧
      asymPrivBar G p = Upper.asymConst p * theta G :=
  ⟨storageCap_le hD hp0 hp hT, (arrow_privacy hD hp0 hp).2⟩

/-- **Eq. (bridge) in the division form**: `C_T / (1 - h(p_T)) ≤ θ(𝒢) = σ̄ / Γ`. -/
theorem bridge_converse_div (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) :
    storageCap G p T / (1 - Upper.binEntBits (ptime p T)) ≤ theta G ∧
      asymPrivBar G p / Upper.asymConst p = theta G := by
  obtain ⟨h1, h2⟩ := bridge_converse hD hp0 hp hT
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (one_sub_binEntBits_ptime_pos hp T), mul_comm]
    exact h1
  · rw [h2, mul_div_cancel_left₀ _ (asymConst_pos hp0 hp).ne']

/-- At `T = 1` the storage capacity is at most the maximal hidden one-step mutual information per
site of the capacity theorem, `M̄ = C₁ θ`. -/
theorem storageCap_one_le_memBar (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) : storageCap G p 1 ≤ memBar G p := by
  have h1 := storageCap_le hD hp0 hp le_rfl
  have hc : capAlpha 1 p = 1 - Upper.binEntBits p := by
    have := Upper.binEntBits_eq p
    rw [capAlpha_one]
    linarith
  have hp1 : ptime p 1 = p := ptime_one p
  rw [(theorem7_memory hD hp0 hp).2, hc]
  rwa [hp1] at h1

end Family

/-! ## Non-vacuity: the family of paths -/

section Paths

/-- On the family of paths, rate `0` is achievable at every budget `b ≥ 0` with vanishing error
(the trivial scheme on paths of growing length and growing width). -/
theorem achievable_pathGraph {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) (c : PrepCost) {b : ℝ}
    (hb : 0 ≤ b) : Achievable (fun m : ℕ => SimpleGraph.pathGraph (m + 1)) p T c b 0 0 := by
  refine ⟨0, id, id, fun j => trivialScheme _ hp0 hp1 0 j, ?_, tendsto_id,
    fun δ hδ => Eventually.of_forall fun j => ?_⟩
  · simp only [id, Fintype.card_fin]
    exact tendsto_add_atTop_nat 1
  · simp only [id, trivialScheme_bits, trivialScheme_err, trivialScheme_cost, zero_div]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **The hypotheses are satisfiable.** On the family of paths (maximum degree `2`, `θ = 0`), for
`0 < p < 1/2` and `T ≥ 1`: `C_T = 0`, `ρ_max = 0` at every budget `b ≥ 0` for both costs, and
`σ̄ = 0`; the bounds of `bridge_converse` are attained. -/
theorem bridge_pathGraph {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {T : ℕ} (hT : 1 ≤ T) :
    let G := fun m : ℕ => SimpleGraph.pathGraph (m + 1)
    storageCap G p T = 0 ∧ (∀ (c : PrepCost) (b : ℝ), 0 ≤ b → rateMax G p T c 0 b = 0) ∧
      asymPrivBar G p = 0 := by
  intro G
  have hD : ∀ m, MaxDegreeLE (G m) 2 := fun m v => pathGraph_degree_le (m + 1) v
  have hθ : theta G = 0 := theta_pathGraph_succ
  refine ⟨le_antisymm ?_ (storageCap_nonneg hD hp0 hp hT), fun c b hb => le_antisymm ?_ ?_, ?_⟩
  · simpa [hθ] using storageCap_le hD hp0 hp hT
  · simpa [hθ, curveF_zero_left] using rateMax_le hD hp0 hp hT c b
  · refine le_csSup ⟨0, fun r hr => ?_⟩ (zero_mem_rateRegion c 0 hb)
    simpa [hθ, curveF_zero_left] using rateRegion_le hD hp0 hp hT zero_le_one hr
  · rw [(arrow_privacy hD hp0 hp).2, hθ, mul_zero]

end Paths

end Irrev.Bridge
