import IrrevReplSimGraph
import IrrevCapQuant
import IrrevBridgeConverse

/-!
# The simulation half of Theorem 1 for the panels row

The simulation direction of Theorem 1 ("task replacement") of the note "What does the graph
decide? A replacement theorem for hidden communication on graphs" for the panels row, with the
order of limits of page 3 and the exact privacy condition of the repository, `Local.Private k P`.

* `exists_sAK_le_theta`: for a family of graphs, every `a > 0` and `ε > 0`, there is `K₀` with
  `s_{a,K}(G) ≤ θ + ε` for all `K ≥ K₀` and all graphs of the family (θ of eq. (1)).
* `tendsto_capRenyi`: `C_α → C_1` as `α → 1` (the binary Rényi entropy tends to `h(p)`);
  `exists_capRenyi_le`: some `α > 1` has `C_α ≤ C_1 + η`; `capRenyi_le_one`.
* `simulation_family`: for every `δ > 0` there is `c > 0` depending only on `p` and `δ` such that,
  for every family of graphs of degree at most `D` and every range `R`, all widths `k ≥ k₀` and
  every system of model (1) on a graph of the family that is private at width `k`, one call can be
  simulated by a one-way public-coin protocol with
  `log₂ M ≤ n (θ C_1 + δ) + log₂ n + 2` and `TV(out x, P_x) ≤ 2 · 2^{-c n} + e^{-n/2}` for every
  input `x` (`n` sites, `θ` of the family, `C_1 = 1 - h(p)`).
* `simulation_family_eventually`: the form of Theorem 1, "⌈n(r + δ)⌉ bits per call suffice for
  simulation with error o(1)", `r = θ C_1`: given `δ` and a target error `η > 0`, the protocol
  has `M ≤ 2^⌈n(r + δ)⌉` messages and error at most `η` on all graphs with enough sites.
* `coin_nonvacuous`: the hypotheses are satisfiable (fair coins on any graph, any `R`, `k`, `p`).
-/

noncomputable section

namespace Irrev.Repl.Sim

open Finset Filter Topology Irrev Irrev.Cap.Upper

universe u v

/-! ## The geometric quantity -/

section Theta

variable {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]

/-- **Uniform choice of the width.** For every `a > 0` and `ε > 0` there is `K₀` such that
`s_{a,K}(G) ≤ θ + ε` for every `K ≥ K₀` and every graph `G` of the family. -/
theorem exists_sAK_le_theta {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ∀ i, Cap.sAK (G i) a K ≤ Cap.theta G + ε := by
  have h1 : Cap.thetaInner G a < Cap.theta G + ε :=
    (Cap.thetaInner_le_theta ha).trans_lt (by linarith)
  obtain ⟨K₀, hK₀⟩ := exists_lt_of_ciInf_lt (f := Cap.supSAK G a) h1
  refine ⟨K₀, fun K hK i => ?_⟩
  calc Cap.sAK (G i) a K ≤ Cap.sAK (G i) a K₀ := Cap.sAK_anti_K a hK
    _ ≤ Cap.supSAK G a K₀ := Cap.le_supSAK a K₀ i
    _ ≤ Cap.theta G + ε := hK₀.le

end Theta

/-! ## Rényi continuity -/

section Renyi

/-- **Rényi continuity**: `C_α = 1 - H_α(p) → 1 - h(p) = C_1` as `α → 1`, `α ≠ 1`. -/
theorem tendsto_capRenyi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun α => capRenyi α p) (𝓝[≠] 1) (𝓝 (capOne p)) := by
  set φ : ℝ → ℝ := fun α => Real.log (p ^ α + (1 - p) ^ α) with hφ
  have hq : 0 < 1 - p := by linarith
  have hd : HasDerivAt φ (-Real.binEntropy p) 1 := by
    have h1 := (Real.hasStrictDerivAt_const_rpow hp0 1).hasDerivAt
    have h2 := (Real.hasStrictDerivAt_const_rpow hq 1).hasDerivAt
    have h3 := (h1.add h2).log (by simp)
    convert h3 using 1
    simp only [Pi.add_apply, Real.rpow_one, Real.binEntropy, Real.log_inv]
    have : p + (1 - p) = 1 := by ring
    rw [this, div_one]
    ring
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have hlim : Tendsto (fun α => 1 + slope φ 1 α / Real.log 2) (𝓝[≠] 1)
      (𝓝 (1 + -Real.binEntropy p / Real.log 2)) := (hs.div_const _).const_add 1
  have heq : capOne p = 1 + -Real.binEntropy p / Real.log 2 := by
    unfold capOne binEntBits
    ring
  rw [heq]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.2 hα
  have hα2 : 1 - α ≠ 0 := fun h => hα1 (by linarith)
  have hφ1 : φ 1 = 0 := by simp [hφ]
  have hl2 : Real.log 2 ≠ 0 := by positivity
  rw [slope_def_field, hφ1]
  unfold capRenyi renyiEntBit Real.logb
  simp only [hφ]
  field_simp
  ring

/-- Some `α > 1` has `C_α ≤ C_1 + η`. -/
theorem exists_capRenyi_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {η : ℝ} (hη : 0 < η) :
    ∃ α : ℝ, 1 < α ∧ capRenyi α p ≤ capOne p + η := by
  have hsub : Set.Ioi (1 : ℝ) ⊆ {1}ᶜ := fun x hx =>
    Set.mem_compl_singleton_iff.2 (ne_of_gt (Set.mem_Ioi.1 hx))
  have h := (tendsto_capRenyi hp0 hp1).mono_left (nhdsWithin_mono 1 hsub)
  have hev := h.eventually (Iio_mem_nhds (by linarith : capOne p < capOne p + η))
  obtain ⟨α, hα, hα1⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨α, hα1, (le_of_lt hα)⟩

/-- `C_α ≤ 1` for `α > 1`. -/
theorem capRenyi_le_one {α p : ℝ} (hα : 1 < α) (hp0 : 0 < p) (hp1 : p < 1) :
    capRenyi α p ≤ 1 := by
  have hq0 : 0 < 1 - p := by linarith
  have h1 : p ^ α ≤ p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hα.le
  have h2 : (1 - p) ^ α ≤ 1 - p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) hα.le
  have hs : 0 < p ^ α + (1 - p) ^ α := by positivity
  have hl : Real.logb 2 (p ^ α + (1 - p) ^ α) ≤ 0 :=
    Real.logb_nonpos (by norm_num) hs.le (by linarith)
  have hr : 0 ≤ renyiEntBit α p := div_nonneg_of_nonpos hl (by linarith)
  unfold capRenyi
  linarith

end Renyi

/-! ## The simulation half of Theorem 1, panels row -/

section Family

/-- **Theorem 1, simulation, panels row.** For `0 < p ≤ 1/2` and `δ > 0` there is `c > 0`
(depending only on `p` and `δ`) such that for every family `G` of graphs of degree at most `D`
and every range `R` there is a width `k₀` with the following property. For every `k ≥ k₀`, every
graph `G i` of the family with `n ≥ 1` sites and every system `P` of model (1) on it (range `R`,
flips of rate `p`) that is private at width `k`, one call of `P` is simulated by a one-way
public-coin protocol with `log₂ M ≤ n (θ C_1 + δ) + log₂ n + 2` and
`TV(out x, P_x) ≤ 2 · 2^{-c n} + e^{-n/2}` for every input `x`. -/
theorem simulation_family {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ι : Type u} {V : ι → Type v} [∀ i, Fintype (V i)]
      [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
      (D R : ℕ), (∀ i, MaxDegreeLE (G i) D) →
      ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ (i : ι) (P : Config (V i) → Config (V i) → ℝ)
        (π : Config (V i) → ℝ), IsFlipSystem (G i) R p P π → Bridge.Local.Private k P →
        1 ≤ Fintype.card (V i) →
        ∃ S : OneWay (Config (V i)) (Config (V i)),
          Real.logb 2 S.M ≤ Fintype.card (V i) * (Cap.theta G * capOne p + δ) +
            Real.logb 2 (Fintype.card (V i)) + 2 ∧
          ∀ x, tv (S.out x) (P x) ≤
            2 * 2 ^ (-(c * Fintype.card (V i))) + Real.exp (-(Fintype.card (V i) / 2)) := by
  obtain ⟨α, hα1, hαC⟩ := exists_capRenyi_le hp0 (by linarith : p < 1) (by linarith : 0 < δ / 4)
  refine ⟨(α - 1) * (δ / 4), mul_pos (by linarith) (by linarith), ?_⟩
  intro ι V _ _ G _ D R hD
  have hv : (0 : ℝ) < 2 * (D + 1) ^ R := by positivity
  set a : ℝ := δ / (8 * (2 * (D + 1) ^ R)) with ha_def
  have ha : 0 < a := by positivity
  have hva : 2 * ((D : ℝ) + 1) ^ R * a = δ / 8 := by
    rw [ha_def]
    field_simp
  obtain ⟨K₀, hK₀⟩ := exists_sAK_le_theta G ha (by linarith : 0 < δ / 8)
  refine ⟨max K₀ 1, fun k hk i P π hsys hpriv hn => ?_⟩
  have hk1 : 1 ≤ k := le_of_max_le_right hk
  have hkK : K₀ ≤ k := le_of_max_le_left hk
  set n : ℝ := (Fintype.card (V i) : ℝ) with hn_def
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn_def]
    exact_mod_cast hn
  set θ := Cap.theta G with hθ_def
  have hθ0 : 0 ≤ θ := Cap.theta_nonneg
  have hθ1 : θ ≤ 1 := Cap.theta_le_one
  have hC1 := capOne_nonneg p
  set L : ℝ := n * (θ * capOne p + δ) with hL_def
  have hL : 0 ≤ L := mul_nonneg (by linarith) (by positivity)
  obtain ⟨S, hM, hS⟩ := simulation_graph (R := R) (hD i) hk1 ha.le hp0 hp hsys hpriv hα1 L
  rw [← hn_def] at hM hS
  refine ⟨S, ?_, fun x => (hS x).trans ?_⟩
  · rw [hM]
    have := logb_messages_le hL hn1
    linarith
  · have hsA : sFrac (G i) a k ≤ θ + δ / 8 := by
      rw [Cap.sFrac_eq_sAK]
      exact hK₀ k hkK i
    have hCα0 : 0 ≤ capRenyi α p := capRenyi_nonneg (by linarith) hα1.ne' hp0 hp
    have hCα1 : capRenyi α p ≤ 1 := capRenyi_le_one hα1 hp0 (by linarith)
    have hθ' : capRenyi α p * (sFrac (G i) a k + 2 * (D + 1) ^ R * a) ≤
        θ * capOne p + δ / 2 := by
      rw [hva]
      have h1 : capRenyi α p * (sFrac (G i) a k + δ / 8) ≤ capRenyi α p * (θ + δ / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hCα0
      have h2 : capRenyi α p * θ ≤ (capOne p + δ / 4) * θ :=
        mul_le_mul_of_nonneg_right hαC hθ0
      nlinarith
    have hexp : (α - 1) * (n * capRenyi α p * (sFrac (G i) a k + 2 * (D + 1) ^ R * a) - L) ≤
        -((α - 1) * (δ / 4) * n) := by
      have e : n * capRenyi α p * (sFrac (G i) a k + 2 * (D + 1) ^ R * a) - L =
          n * (capRenyi α p * (sFrac (G i) a k + 2 * (D + 1) ^ R * a) -
            (θ * capOne p + δ)) := by
        rw [hL_def]
        ring
      rw [e]
      have h3 : n * (capRenyi α p * (sFrac (G i) a k + 2 * (D + 1) ^ R * a) -
          (θ * capOne p + δ)) ≤ n * (-(δ / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hα0 : 0 ≤ α - 1 := by linarith
      have h5 : 0 ≤ (α - 1) * δ * n / 4 :=
        div_nonneg (mul_nonneg (mul_nonneg hα0 hδ.le) (by linarith)) (by norm_num)
      calc (α - 1) * (n * (capRenyi α p * (sFrac (G i) a k + 2 * (D + 1) ^ R * a) -
            (θ * capOne p + δ))) ≤ (α - 1) * (n * (-(δ / 2))) :=
            mul_le_mul_of_nonneg_left h3 hα0
        _ = -((α - 1) * (δ / 4) * n) - (α - 1) * δ * n / 4 := by ring
        _ ≤ -((α - 1) * (δ / 4) * n) := sub_le_self _ h5
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    linarith

/-- For `δ, c, η > 0`, all large `n` have `log₂ n + 2 ≤ δ n` and `2 · 2^{-c n} + e^{-n/2} ≤ η`. -/
theorem eventually_bounds {δ c η : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n ∧ Real.logb 2 n + 2 ≤ δ * n ∧
      2 * 2 ^ (-(c * n)) + Real.exp (-((n : ℝ) / 2)) ≤ η := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ n : ℕ in atTop, ‖Real.log n‖ ≤ δ / 2 * Real.log 2 * ‖((n : ℝ))‖ :=
    tendsto_natCast_atTop_atTop.eventually
      (Real.isLittleO_log_id_atTop.bound (by positivity))
  have h2 : ∀ᶠ n : ℕ in atTop, 4 / δ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hr : (0 : ℝ) < 2 ^ (-c) := by positivity
  have hr1 : (2 : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h3 : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ (-c)) ^ n < η / 4 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).eventually (Iio_mem_nhds (by linarith))
  have he1 : Real.exp (-(1 / 2)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by norm_num)
  have h4 : ∀ᶠ n : ℕ in atTop, Real.exp (-(1 / 2)) ^ n < η / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le he1).eventually
      (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h1.and (h2.and (h3.and (h4.and (eventually_ge_atTop 1)))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := hN n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast g5
  refine ⟨g5, ?_, ?_⟩
  · have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by linarith)] at g1
    have hb : Real.logb 2 n ≤ δ / 2 * n := by
      unfold Real.logb
      rw [div_le_iff₀ hl2]
      linarith
    have h4δ : 2 ≤ δ / 2 * n := by
      rw [div_le_iff₀ hδ] at g2
      linarith
    linarith
  · have e3 : (2 : ℝ) ^ (-(c * n)) = ((2 : ℝ) ^ (-c)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    have e4 : Real.exp (-((n : ℝ) / 2)) = Real.exp (-(1 / 2)) ^ n := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [e3, e4]
    linarith

/-- **Theorem 1, simulation, panels row, in the form "`⌈n(r + δ)⌉` bits per call suffice for
simulation with error `o(1)`"**, `r = θ C_1`. For `δ > 0` and a target error `η > 0` there is
`n₀` (depending only on `p`, `δ`, `η`) such that for every family of graphs of degree at most
`D` and every range `R` there is `k₀` with: every system of model (1) private at a width `k ≥ k₀`
on a graph of the family with `n ≥ n₀` sites is simulated by a one-way public-coin protocol with
at most `2^⌈n(r + δ)⌉` messages and error at most `η` for every input. -/
theorem simulation_family_eventually {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {δ : ℝ}
    (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {ι : Type u} {V : ι → Type v} [∀ i, Fintype (V i)]
      [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
      (D R : ℕ), (∀ i, MaxDegreeLE (G i) D) →
      ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ (i : ι) (P : Config (V i) → Config (V i) → ℝ)
        (π : Config (V i) → ℝ), IsFlipSystem (G i) R p P π → Bridge.Local.Private k P →
        n₀ ≤ Fintype.card (V i) →
        ∃ S : OneWay (Config (V i)) (Config (V i)),
          S.M ≤ 2 ^ ⌈Fintype.card (V i) * (Cap.theta G * capOne p + δ)⌉₊ ∧
          ∀ x, tv (S.out x) (P x) ≤ η := by
  obtain ⟨c, hc, hfam⟩ := simulation_family.{u, v} hp0 hp (by linarith : 0 < δ / 2)
  obtain ⟨N, hN⟩ := eventually_bounds (by linarith : 0 < δ / 2) hc hη
  refine ⟨N, ?_⟩
  intro ι V _ _ G _ D R hD
  obtain ⟨k₀, hk₀⟩ := hfam G D R hD
  refine ⟨k₀, fun k hk i P π hsys hpriv hn => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hN _ hn
  obtain ⟨S, hS1, hS2⟩ := hk₀ k hk i P π hsys hpriv g1
  refine ⟨S, ?_, fun x => (hS2 x).trans g3⟩
  set b := ⌈(Fintype.card (V i) : ℝ) * (Cap.theta G * capOne p + δ)⌉₊ with hb
  have hlb : Real.logb 2 S.M ≤ b := by
    refine hS1.trans (le_trans ?_ (Nat.le_ceil _))
    linarith
  rcases Nat.eq_zero_or_pos S.M with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have hM : (S.M : ℝ) ≤ (2 : ℝ) ^ (b : ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hpos)).1 hlb
    rw [Real.rpow_natCast] at hM
    exact_mod_cast hM

end Family

/-! ## Non-vacuity -/

/-- The hypotheses of `simulation_graph` and `simulation_family` are satisfiable: fair coins
are a system of model (1) on every graph, at every range and flip rate, private at every width. -/
theorem coin_nonvacuous {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R k : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsFlipSystem G R p coinKernel uniformLaw ∧ Bridge.Local.Private k (coinKernel (V := V)) :=
  ⟨isFlipSystem_coin G R hp0 hp1, Bridge.Local.private_coin k⟩

end Irrev.Repl.Sim
