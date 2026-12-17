import IrrevBridgeAchTheoremProfile
import IrrevBridgeAchTheoremSelect
import IrrevBridgeAchCodeGeneral
import IrrevBridgeAchEstimates

/-! # Theorems 1 and 2 of the bridge paper

Headline statements of `bridge.tex` ("The cost of hidden memory on graphs"), Theorems 1 and 2 and
eq. (bridge), for the uniform stationary law, with both the converse (`IrrevBridgeTheorem`,
`IrrevBridgeDeadlines`) and the attainability: the coding theorem on the effective channel
(`code_deadlines`), its realization on the graphs (`realize_on_graph`) and the selection of the
graphs (`deadlines_of_code`). For a family `𝒢` of finite graphs of maximum degree at most `D`,
`0 < p < 1/2`, `θ = θ(𝒢)` (`theta G`):

* `theorem2_achievable`: **attainability of Theorem 2.** If the rate vector `(ρ_i, Δ_i)`
  (`ρ_i ≥ 0`, `Δ_i ≥ 1`) satisfies (recur) with `θ` from `c₀ = min{θ, b}`, then for every `δ > 0`
  the rates `ρ_i - δ` are achievable at budget `b + δ` and vanishing error, for both preparation
  costs (graphs of every size are needed only for `θ = 0`).
* `theorem2`: **Theorem 2**, the closed region at vanishing error:
  `(recur) ⟺ ∀ δ > 0, (ρ_i - δ)_i achievable at budget b + δ`. `theorem2_of_pos`: the same
  without the size hypothesis when `θ > 0`.
* `theorem1_achievable`, `mem_rateRegion_curveF`: `(b, F_{θ,T}(b))` is in the closed region.
* `rateMax_eq`, `storageCap_eq`, `theorem1`: **Theorem 1 at vanishing error**:
  `ρ_max(b) = F_{θ,T}(b)` for both budgets and `C_T = θ [1 - h(p_T)]`.
* `bridge`: **eq. (bridge)**, `C_T / (1 - h(p_T)) = θ(𝒢) = σ̄ / Γ`.
-/

noncomputable section

namespace Irrev.Bridge.Ach.Thm

open Finset Filter Topology Real Irrev Irrev.Cap Irrev.Bridge Irrev.Bridge.Ach

variable {p : ℝ}

/-! ## The recursion -/

theorem curveF_zero_right (s : ℝ) (t : ℕ) : curveF p s t 0 = 0 := by
  rcases le_or_gt s 0 with hs | hs
  · exact curveF_of_nonpos hs t 0
  · rw [curveF_of_pos hs, zero_div, min_eq_left zero_le_one, gerberPhi_zero, mul_zero]

/-- From `c₀ = 0`, nonnegative rates satisfying (recur) all vanish. -/
theorem rate_nonpos_of_recurOK_zero {s : ℝ} :
    ∀ {L : List (ℝ × ℕ)}, (∀ y ∈ L, 0 ≤ y.1) → RecurOK p s 0 L → ∀ y ∈ L, y.1 ≤ 0
  | [], _, _ => by simp
  | x :: L, hr, h => by
    rw [recurOK_cons, curveF_zero_right] at h
    have hx0 : 0 ≤ x.1 := hr x (by simp)
    have hx : x.1 = 0 := by linarith [h.1]
    have h2 : RecurOK p s 0 L := by
      have := h.2
      rwa [hx, sub_zero] at this
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx.le
    · exact rate_nonpos_of_recurOK_zero (fun z hz => hr z (List.mem_cons_of_mem _ hz)) h2 y hy

/-- The rates of (recur) at `s ≥ 0` are at most `s`. -/
theorem rate_le_of_recurOK (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ∀ {c : ℝ} {L : List (ℝ × ℕ)}, RecurOK p s c L → ∀ y ∈ L, y.1 ≤ s
  | _, [], _ => by simp
  | c, x :: L, h => by
    rw [recurOK_cons] at h
    have hx := curveF_le_self hp0 hp1 hs x.2 c
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · linarith [h.1]
    · exact rate_le_of_recurOK hp0 hp1 hs h.2 y hy

/-- The per-vertex rate `(θ - δ/2) max(0, ρ/θ - δ/2)` is at least `ρ - δ` for `ρ ≤ θ ≤ 1`. -/
theorem rate_arith {ρ θ δ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hρ : ρ ≤ θ) (hδ : 0 < δ) :
    ρ - δ ≤ (θ - δ / 2) * max 0 (ρ / θ - δ / 2) := by
  have hx : ρ / θ ≤ 1 := (div_le_one hθ).2 hρ
  have hρe : ρ = θ * (ρ / θ) := by field_simp
  have h3 : θ * δ ≤ δ := mul_le_of_le_one_left hδ.le hθ1
  rcases le_total (ρ / θ - δ / 2) 0 with h | h
  · rw [max_eq_left h, mul_zero]
    have : θ * (ρ / θ) ≤ θ * (δ / 2) := mul_le_mul_of_nonneg_left (by linarith) hθ.le
    linarith
  · rw [max_eq_right h]
    have h4 : ρ / θ * δ ≤ δ := mul_le_of_le_one_left hδ.le hx
    nlinarith [sq_nonneg δ]

/-! ## Attainability of Theorem 2 for `c₀ = min{θ, b} > 0` -/

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj] {D : ℕ}

/-- **Attainability of Theorem 2 for `min{θ, b} > 0`**: the superposition profile
(`exists_superposition`), the coding theorem on the effective channel at the per-site rates
`max(0, ρ_i/θ - δ/2)` (`code_deadlines`) and the selection of the graphs at `θ₀ = θ - δ/2`
(`deadlines_of_code`). -/
theorem achievable_of_recurOK_pos (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) (c : PrepCost) {b : ℝ} (hc₀ : 0 < min (theta G) b) {rs : List (ℝ × ℕ)}
    (hΔ : ∀ y ∈ rs, 1 ≤ y.2) (hr : ∀ y ∈ rs, 0 ≤ y.1)
    (h : RecurOK p (theta G) (min (theta G) b) rs) {δ : ℝ} (hδ : 0 < δ) :
    DeadlinesAchievable G p c (b + δ) 0 (rs.map fun y => (y.1 - δ, y.2)) := by
  have hθ : 0 < theta G := hc₀.trans_le (min_le_left _ _)
  have hθ1 : theta G ≤ 1 := theta_le_one
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨β, ξ, hβ0, hβmono, hβL, hξ, hξδ, hξ1, hcost, hslack⟩ :=
    exists_superposition hp0 hp hθ hc₀ (min_le_left _ _) hδ hr h
  have hlen : (rs.map fun y => (max 0 (y.1 / theta G - δ / 2), y.2)).length = rs.length :=
    List.length_map _
  have hr' : ∀ y ∈ rs.map (fun y => (max 0 (y.1 / theta G - δ / 2), y.2)), 0 ≤ y.1 := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact le_max_left _ _
  have hΔ' : ∀ y ∈ rs.map (fun y => (max 0 (y.1 / theta G - δ / 2), y.2)), 1 ≤ y.2 := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hΔ z hz
  have hsnd : ∀ k : ℕ,
      ((rs.map fun y => (max 0 (y.1 / theta G - δ / 2), y.2)).take k).map Prod.snd =
        (rs.take k).map Prod.snd := by
    intro k
    rw [← List.map_take, List.map_map]
    rfl
  have hcode := code_deadlines sphereLB ballUB hoeffdingWt hp0 hp
    (rs.map fun y => (max 0 (y.1 / theta G - δ / 2), y.2)) hβ0
    (fun j hj => hβmono j (by rwa [hlen] at hj)) (by rw [hlen]; exact hβL) hr' hξ
    (fun i j hj hij => by
      rw [hsnd, List.getElem_map]
      exact hslack i j (by rwa [hlen] at hj) hij)
  have hv : Upper.binEntBits (β 0) - ξ ≤ 1 := by
    linarith [Upper.binEntBits_le_one (β 0)]
  have hach := deadlines_of_code hD hp0 hp c hθ hΔ' hr' hv hcode
    (show theta G - δ / 2 < theta G by linarith) (show (0 : ℝ) < δ / 2 by linarith)
  refine deadlinesAchievable_mono ?_ ?_ hach
  · have e : theta G * (1 - (Upper.binEntBits (β 0) - ξ)) = min (theta G) b + theta G * ξ := by
      rw [← hcost]
      ring
    have h1 : min (theta G) b ≤ b := min_le_right _ _
    have h2 : theta G * ξ ≤ ξ := mul_le_of_le_one_left hξ.le hθ1
    rw [e]
    linarith
  · unfold RatesLE
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun y hy => ⟨?_, rfl⟩
    exact rate_arith hθ hθ1 (rate_le_of_recurOK hp0.le hp1 hθ.le h y hy) hδ

end Irrev.Bridge.Ach.Thm

namespace Irrev.Bridge

open Finset Filter Topology Real Irrev Irrev.Cap

section Family

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj] {D : ℕ} {p : ℝ} {T : ℕ}

/-! ## Theorem 2 -/

/-- **Attainability of Theorem 2** (Sections "Several messages with different lifetimes" to
"Packing with a common mask in both tests"). If the rate vector `(ρ_i, Δ_i)` with `ρ_i ≥ 0` and
gaps `Δ_i ≥ 1` satisfies (recur) with `θ(𝒢)` from `c₀ = min{θ(𝒢), b}`, then for every `δ > 0`
the rate vector `(ρ_i - δ, Δ_i)` is achievable at budget `b + δ` and vanishing error, for both
preparation costs. The family is
assumed to contain graphs of every size (automatic when `θ(𝒢) > 0`,
`exists_card_ge_of_theta_pos`). -/
theorem theorem2_achievable (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hbig : ∀ N : ℕ, ∃ i, N ≤ Fintype.card (V i)) (c : PrepCost) {b : ℝ} (hb : 0 ≤ b)
    {rs : List (ℝ × ℕ)} (hΔ : ∀ y ∈ rs, 1 ≤ y.2) (hr : ∀ y ∈ rs, 0 ≤ y.1)
    (h : RecurOK p (theta G) (min (theta G) b) rs) {δ : ℝ} (hδ : 0 < δ) :
    DeadlinesAchievable G p c (b + δ) 0 (rs.map fun y => (y.1 - δ, y.2)) := by
  rcases (le_min (theta_nonneg (G := G)) hb).eq_or_lt with h0 | h0
  · rw [← h0] at h
    have hneg := Ach.Thm.rate_nonpos_of_recurOK_zero hr h
    refine Ach.Thm.deadlines_of_nonpos hp0.le (by linarith) hbig c (by linarith) ?_ ?_
    · intro y hy
      rw [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact hΔ z hz
    · intro y hy
      rw [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      linarith [hneg z hz]
  · exact Ach.Thm.achievable_of_recurOK_pos hD hp0 hp c h0 hΔ hr h hδ

/-- **Theorem 2** ("Several messages with different lifetimes"), the closed region at vanishing
error: for a budget `b ≥ 0`, gaps `Δ_i ≥ 1` and rates `ρ_i ≥ 0`, the rate vector satisfies the
recursion (recur) with `θ(𝒢)` from `c₀ = min{θ(𝒢), b}` (`c_i = F_{θ,Δ_i}(c_{i-1}) - ρ_i ≥ 0`) if
and only if for every `δ > 0` the rates `ρ_i - δ` are achievable at budget `b + δ` and vanishing
error, for the average and the pointwise budget. The family is assumed to contain graphs of every
size (`theorem2_of_pos`: not needed when `θ(𝒢) > 0`). -/
theorem theorem2 (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hbig : ∀ N : ℕ, ∃ i, N ≤ Fintype.card (V i)) (c : PrepCost) {b : ℝ} (hb : 0 ≤ b)
    {rs : List (ℝ × ℕ)} (hΔ : ∀ y ∈ rs, 1 ≤ y.2) (hr : ∀ y ∈ rs, 0 ≤ y.1) :
    RecurOK p (theta G) (min (theta G) b) rs ↔
      ∀ δ > 0, DeadlinesAchievable G p c (b + δ) 0 (rs.map fun y => (y.1 - δ, y.2)) := by
  refine ⟨fun h δ hδ => theorem2_achievable hD hp0 hp hbig c hb hΔ hr h hδ, fun h => ?_⟩
  have hp1 : p ≤ 1 := by linarith
  have hq : ∀ r : ℝ, Tendsto (fun δ : ℝ => r - δ) (𝓝[>] 0) (𝓝 r) := by
    intro r
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous fun δ : ℝ => r - δ := by fun_prop
    simpa using this.tendsto 0
  have hc : Tendsto (fun δ : ℝ => min (theta G) (b + δ)) (𝓝[>] 0) (𝓝 (min (theta G) b)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous fun δ : ℝ => min (theta G) (b + δ) := by fun_prop
    simpa using this.tendsto 0
  have key := RecurOK.of_tendsto hp0.le hp1 tendsto_const_nhds (q := fun δ r => r - δ) hq rs hc
    (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => theorem2_converse hD hp0 hp (h δ hδ))
  have e : (rs.map fun y : ℝ × ℕ => (y.1, y.2)) = rs := by simp
  rwa [e] at key

/-- **Theorem 2 for `θ(𝒢) > 0`**: the same equivalence, graphs of every size being automatic. -/
theorem theorem2_of_pos (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hθ : 0 < theta G) (c : PrepCost) {b : ℝ} (hb : 0 ≤ b) {rs : List (ℝ × ℕ)}
    (hΔ : ∀ y ∈ rs, 1 ≤ y.2) (hr : ∀ y ∈ rs, 0 ≤ y.1) :
    RecurOK p (theta G) (min (theta G) b) rs ↔
      ∀ δ > 0, DeadlinesAchievable G p c (b + δ) 0 (rs.map fun y => (y.1 - δ, y.2)) :=
  theorem2 hD hp0 hp (Ach.Thm.exists_card_ge_of_theta_pos hθ) c hb hΔ hr

/-! ## Theorem 1 -/

/-- **Attainability of Theorem 1** (Theorem 2 with one deadline): for `θ(𝒢) > 0`, a deadline
`T ≥ 1`, a budget `b ≥ 0` and every `δ > 0`, the rate `F_{θ,T}(b) - δ` is achievable at budget
`b + δ` and vanishing error, for both preparation costs. -/
theorem theorem1_achievable (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) (c : PrepCost) {b : ℝ} (hb : 0 ≤ b) (hθ : 0 < theta G) {δ : ℝ} (hδ : 0 < δ) :
    Achievable G p T c (b + δ) 0 (curveF p (theta G) T b - δ) := by
  have hp1 : p ≤ 1 := by linarith
  have hF : 0 ≤ curveF p (theta G) T b := curveF_nonneg hp0.le hp1 _ _ _
  have h : RecurOK p (theta G) (min (theta G) b) [(curveF p (theta G) T b, T)] := by
    rw [recurOK_cons, curveF_min_left, sub_self]
    exact ⟨le_rfl, trivial⟩
  have := theorem2_achievable hD hp0 hp (Ach.Thm.exists_card_ge_of_theta_pos hθ) c hb
    (by simpa using hT) (by simpa using hF) h hδ
  exact Ach.Thm.achievable_of_deadlines hp0.le hp1 (by simpa using this)

/-- The point `(b, F_{θ,T}(b))` belongs to the closed region at vanishing error. -/
theorem mem_rateRegion_curveF (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) (c : PrepCost) {b : ℝ} (hb : 0 ≤ b) :
    (b, curveF p (theta G) T b) ∈ rateRegion G p T c 0 := by
  rcases (theta_nonneg (G := G)).eq_or_lt with h0 | h0
  · rw [← h0, curveF_zero_left]
    exact zero_mem_rateRegion c 0 hb
  · have hlim : Tendsto (fun δ : ℝ => (b + δ, curveF p (theta G) T b - δ)) (𝓝[>] 0)
        (𝓝 (b, curveF p (theta G) T b)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous fun δ : ℝ => (b + δ, curveF p (theta G) T b - δ) := by fun_prop
      simpa using this.tendsto 0
    unfold rateRegion
    refine isClosed_closure.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact subset_closure (Or.inl (theorem1_achievable hD hp0 hp hT c hb h0 hδ))

/-- **Theorem 1, vanishing error**: `ρ_max(b) = F_{θ,T}(b)` at every budget `b ≥ 0`, for the
average and the pointwise budget. -/
theorem rateMax_eq (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) (hT : 1 ≤ T)
    (c : PrepCost) {b : ℝ} (hb : 0 ≤ b) :
    rateMax G p T c 0 b = curveF p (theta G) T b := by
  refine le_antisymm (rateMax_le hD hp0 hp hT c b)
    (le_csSup ⟨curveF p (theta G) T b, fun r hr => ?_⟩ (mem_rateRegion_curveF hD hp0 hp hT c hb))
  simpa using rateRegion_le hD hp0 hp hT zero_le_one hr

/-- **The storage capacity**: `C_T = θ(𝒢) [1 - h(p_T)]`. -/
theorem storageCap_eq (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) : storageCap G p T = (1 - Upper.binEntBits (ptime p T)) * theta G := by
  have hp1 : p ≤ 1 := by linarith
  refine le_antisymm (storageCap_le hD hp0 hp hT) ?_
  have hmem := mem_rateRegion_curveF hD hp0 hp hT PrepCost.average (theta_nonneg (G := G))
  have hF : curveF p (theta G) T (theta G) = (1 - Upper.binEntBits (ptime p T)) * theta G := by
    rcases (theta_nonneg (G := G)).eq_or_lt with h0 | h0
    · rw [← h0, curveF_zero_left, mul_zero]
    · rw [curveF_sat h0 le_rfl, mul_comm]
  rw [← hF]
  refine le_csSup ⟨(1 - Upper.binEntBits (ptime p T)) * theta G, fun r ⟨c, b, hr⟩ => ?_⟩
    ⟨.average, theta G, hmem⟩
  have h := rateRegion_le hD hp0 hp hT zero_le_one hr
  simp only [sub_zero, mul_one] at h
  rw [mul_comm]
  exact h.trans (curveF_le_sat hp0.le hp1 theta_nonneg T b)

/-- **Theorem 1** (uniform stationary law, vanishing error). For a family of graphs of maximum
degree at most `D`, `0 < p < 1/2` and a deadline `T ≥ 1`: for both preparation budgets the largest
rate of the closed region at budget `b ≥ 0` is `F_{θ,T}(b)`, and the storage capacity without a
preparation constraint is `C_T = θ(𝒢) [1 - h(p_T)]`. -/
theorem theorem1 (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) (hT : 1 ≤ T) :
    (∀ (c : PrepCost) (b : ℝ), 0 ≤ b → rateMax G p T c 0 b = curveF p (theta G) T b) ∧
      storageCap G p T = (1 - Upper.binEntBits (ptime p T)) * theta G :=
  ⟨fun c _ hb => rateMax_eq hD hp0 hp hT c hb, storageCap_eq hD hp0 hp hT⟩

/-- **Eq. (bridge)**: `C_T / (1 - h(p_T)) = θ(𝒢) = σ̄ / Γ`, the storage capacity at every
deadline and the largest limiting stationary arrow under (privacy) measure the same quantity. -/
theorem bridge (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) (hT : 1 ≤ T) :
    storageCap G p T / (1 - Upper.binEntBits (ptime p T)) = theta G ∧
      asymPrivBar G p / Upper.asymConst p = theta G := by
  refine ⟨?_, (bridge_converse_div hD hp0 hp hT).2⟩
  rw [storageCap_eq hD hp0 hp hT, mul_div_cancel_left₀ _ (one_sub_binEntBits_ptime_pos hp T).ne']

end Family

end Irrev.Bridge
