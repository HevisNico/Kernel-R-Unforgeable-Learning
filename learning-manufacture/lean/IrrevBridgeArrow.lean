import IrrevBridgeLink
import IrrevCapTheorem

/-! # The stationary arrow under privacy

Sections "The stationary arrow" and "Stationary memory and time reversal" of `bridge.tex`, and the
second ratio of eq. (bridge): the largest limiting stationary arrow `σ̄` of systems of model (dyn)
with `uP = u` and (privacy) at width `k`, computed under the unprepared reference process
(uniform law, site labels fixed), is `Γ θ(𝒢)`, `Γ = (1/2 - p) log((1-p)/p)`.

* `kWiseFresh_of_private`, `private_of_kWiseFresh`: (privacy) at width `k` is the `k`-wise
  freshness of the observer part (`Observer.KWiseFresh k (zK P)`), read on `𝔽₂`-configurations.
* `coinRecords_of_private`: with the uniform stationary law, (privacy) gives coin records at
  budget `k` ("At most `k` distinct adaptive queries per frame then give fair coin records after
  time zero"), hence `Δ_k = 0` (`obsError_of_private`): the systems of the bridge paper are
  systems of the capacity theorem.
* `construction_private`: the masked Cycle systems of the capacity construction satisfy (privacy)
  at width `⌊K/C⌋`, with the same bounds on `σ` and on the one-step memory.
* `asymPrivRK G p R k`: the largest `σ` of a system of (dyn) at radius `R` with `uP = u` and
  (privacy) at width `k`; `asymPrivBar G p` its value in the order of limits of the capacity
  paper, `sup_R lim_k sup_{G ∈ 𝒢}`.
* `arrow_privacy`: **`σ̄ = Γ θ(𝒢)`**, with the existence of the limits.
-/

noncomputable section

open scoped ENNReal

namespace Irrev.Bridge

open Finset Filter Topology Real Irrev Irrev.Cap Irrev.Network

universe u

/-! ## Privacy, freshness and coin records -/

section Privacy

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {P : Config V → Config V → ℝ}

/-- (privacy) at width `k` is the `k`-wise freshness of the kernel on `𝔽₂`-configurations. -/
theorem kWiseFresh_of_private (h : Local.Private k P) : Observer.KWiseFresh k (zK P) := by
  intro x S hS a
  have h1 := h (cz.symm x) S hS (cz.symm a)
  rw [cylMass_eq_zK, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  rw [h1, one_div, inv_pow]

theorem private_of_kWiseFresh (h : Observer.KWiseFresh k (zK P)) : Local.Private k P :=
  fun x _ hC y => by rw [cylMass_of_kWiseFresh h hC x y, one_div, inv_pow]

theorem private_mono {k k' : ℕ} (hk : k ≤ k') (h : Local.Private k' P) : Local.Private k P :=
  fun x C hC y => h x C (hC.trans hk) y

/-- (privacy) with the uniform stationary law gives coin records at budget `k`. -/
theorem coinRecords_of_private (h : Local.Private k P) : CoinRecords k P uniformLaw :=
  coinRecords_of_kWiseFresh (kWiseFresh_of_private h)

/-- (privacy) gives `Δ_k = 0`: the panels of at most `k` sites are time-symmetric. -/
theorem obsError_of_private (h : Local.Private k P) : Upper.obsError k P uniformLaw = 0 :=
  (coinRecords_of_private h).obsError_eq_zero

end Privacy

/-! ## The masked Cycle systems satisfy (privacy) -/

/-- **The construction of the capacity paper satisfies (privacy).** Fix `D ≥ 1`, `a > 0`,
`0 < η < 1/4` and `0 < p < 1/2`. There are a range `R` and constants `K₀`, `C ≥ 1` such that on
every graph of maximum degree at most `D`, for every `K ≥ K₀` and every nonempty `S` satisfying
(expansion) at `(a, K)`, there are `m` triples with `3m ≥ (1 - η)(|S| - 2|S|/(K+1))` and a system
of (dyn) at range `R` (Cycle with masks and final flips) with `uP = u`, (privacy) at width
`⌊K/C⌋`, `n σ ≥ 3m (Γ - η - ℓ √(η ln 2 / 2))` and `n m₁ ≥ 3m (C₁ - η)`. -/
theorem construction_private (D : ℕ) (hD0 : 0 < D) {a η : ℝ} (ha : 0 < a) (hη0 : 0 < η)
    (hη : η < 1 / 4) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∃ K₀ R C : ℕ, 1 ≤ C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ D) →
      ∀ (K : ℕ) (S : Finset V), K₀ ≤ K → S.Nonempty → LocallyExpanding G a K S →
      ∃ (m : ℕ) (P : Config V → Config V → ℝ),
        (1 - η) * ((#S : ℝ) - 2 * #S / (K + 1)) ≤ 3 * m ∧
        Upper.IsFlipSystem G R p P uniformLaw ∧ Local.Private (K / C) P ∧
        3 * m * (Upper.asymConst p - η - Upper.logOdds p * √(η * Real.log 2 / 2)) ≤
          Fintype.card V * timeAsymmetry P uniformLaw ∧
        3 * m * (capAlpha 1 p - η) ≤ Fintype.card V * Upper.memoryRate P uniformLaw := by
  obtain ⟨K₀, r, C, hC1, -, h4⟩ := lemma4.{u} D hD0 ha hη0 hη
  refine ⟨K₀, r + 4, C, hC1, ?_⟩
  intro V _ _ _ G _ hD K S hK hSne hS
  classical
  obtain ⟨P, hP, h11, -, -, -, B, -, -, A, -, hA4, hind, hrank⟩ := h4 G hD K S hK hSne hS
  obtain ⟨Rs, _, _, e, A₁, hτ, hsrc, hind', hrank'⟩ := exists_layout hP A hA4
  have hp1 : p < 1 := by linarith
  have hd : (Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) : ℝ) ≤ η * #P := by
    rw [hrank']; exact hrank
  have hA₁ := hind' _ hind
  obtain ⟨hσ, hmem, -⟩ := cycle_bounds e B A₁ (hτ := hτ) (hsrc := hsrc) hp0 hp hd
  have hfresh := kWiseFresh_cycKernel e B A₁ (hτ := hτ) (hsrc := hsrc) hp0.le hp1.le hA₁
  have hsys := isFlipSystem_cycKernel e B A₁ (hτ := hτ) (hsrc := hsrc) hp0.le hp1.le
  exact ⟨#P, _, h11, hsys, private_of_kWiseFresh hfresh.1, hσ, hmem⟩

/-! ## The largest arrow under privacy on one graph -/

section Quant

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : ℝ) (R k : ℕ)

/-- The largest stationary arrow `σ = n⁻¹ D(J ‖ J^rev)` of a system of (dyn) at radius `R` with
`uP = u` and (privacy) at width `k`, computed under the uniform law. -/
def asymPrivRK : ℝ :=
  sSup {σ | ∃ P, Upper.IsFlipSystem G R p P uniformLaw ∧ Local.Private k P ∧
    timeAsymmetry P uniformLaw = σ}

variable {G p R k} (hp0 : 0 < p) (hp : p < 1 / 2)
include hp0 hp

theorem bddAbove_asymPriv : BddAbove {σ | ∃ P, Upper.IsFlipSystem G R p P uniformLaw ∧
    Local.Private k P ∧ timeAsymmetry P uniformLaw = σ} :=
  ⟨Real.logb 2 (1 / p), by rintro _ ⟨P, h, -, rfl⟩; exact timeAsymmetry_le_logb hp0 hp.le h⟩

theorem coin_mem_asymPriv : (0 : ℝ) ∈ {σ | ∃ P, Upper.IsFlipSystem G R p P uniformLaw ∧
    Local.Private k P ∧ timeAsymmetry P uniformLaw = σ} :=
  ⟨_, Upper.isFlipSystem_coin G R hp0.le (by linarith), Local.private_coin k, timeAsymmetry_coin⟩

theorem le_asymPrivRK {P : Config V → Config V → ℝ} (h : Upper.IsFlipSystem G R p P uniformLaw)
    (hpr : Local.Private k P) : timeAsymmetry P uniformLaw ≤ asymPrivRK G p R k :=
  le_csSup (bddAbove_asymPriv hp0 hp) ⟨P, h, hpr, rfl⟩

theorem asymPrivRK_nonneg : 0 ≤ asymPrivRK G p R k :=
  le_csSup (bddAbove_asymPriv hp0 hp) (coin_mem_asymPriv hp0 hp)

theorem asymPrivRK_le_logb : asymPrivRK G p R k ≤ Real.logb 2 (1 / p) :=
  csSup_le ⟨0, coin_mem_asymPriv hp0 hp⟩ fun _ ⟨_, h, _, hσ⟩ =>
    hσ ▸ timeAsymmetry_le_logb hp0 hp.le h

theorem asymPrivRK_anti : Antitone fun k => asymPrivRK G p R k := fun _ _ hk =>
  csSup_le_csSup (bddAbove_asymPriv hp0 hp) ⟨0, coin_mem_asymPriv hp0 hp⟩
    fun _ ⟨P, h, hpr, hσ⟩ => ⟨P, h, private_mono hk hpr, hσ⟩

/-- Systems with (privacy) have coin records, so their arrow is bounded as in the capacity
theorem. -/
theorem asymPrivRK_le_asymCoinRK : asymPrivRK G p R k ≤ asymCoinRK G p R k :=
  csSup_le ⟨0, coin_mem_asymPriv hp0 hp⟩ fun _ ⟨_, h, hpr, hσ⟩ =>
    hσ ▸ le_asymCoinRK hp0 hp h (coinRecords_of_private hpr)

/-- The finite upper bound: `A^priv_{R,k}(G) ≤ Γ (s_{a,k}(G) + B a)`, `B = 2 v_R / (1/2 - p)`,
for `k ≥ v_R = (D+1)^R` ("Upper bound on the stationary arrow"). -/
theorem asymPrivRK_le_upper [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D)
    (hk : (D + 1) ^ R ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    asymPrivRK G p R k ≤
      Upper.asymConst p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R / (1 / 2 - p) * a) :=
  (asymPrivRK_le_asymCoinRK hp0 hp).trans
    ((asymCoinRK_le_asymRK hp0 hp).trans (asymRK_le_upper hp0 hp hD hk ha))

end Quant

/-! ## The limit over the family -/

section Family

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) (p : ℝ)

/-- `σ̄`: the maximal limiting stationary arrow under (privacy), `sup_R lim_k sup_{G ∈ 𝒢}`. -/
def asymPrivBar : ℝ := convBar fun R k => familySup fun i => asymPrivRK (G i) p R k

variable {G p} [∀ i, DecidableRel (G i).Adj] {D : ℕ}

/-- **The arrow under privacy**: `σ̄ = Γ θ(𝒢)`, with the limits of the order of [1] (they
exist). The upper bound is the capacity theorem's bound for systems with coin records; the lower
bound is the masked Cycle construction, which satisfies (privacy). -/
theorem arrow_privacy (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) :
    LimitConvention (fun R k => familySup fun i => asymPrivRK (G i) p R k)
      (Upper.asymConst p * theta G) ∧ asymPrivBar G p = Upper.asymConst p * theta G := by
  refine limitConvention_of_construction (fun R k i => asymPrivRK (G i) p R k)
    (Upper.asymConst_nonneg hp0 hp.le) (fun _ _ _ => asymPrivRK_nonneg hp0 hp)
    (fun _ _ _ => asymPrivRK_le_logb hp0 hp) (fun _ _ => asymPrivRK_anti hp0 hp)
    (fun R => ⟨2 * ((D : ℝ) + 1) ^ R / (1 / 2 - p), div_nonneg (by positivity) (by linarith),
      (D + 1) ^ R, fun a ha k hk i => asymPrivRK_le_upper hp0 hp (hD i) hk ha.le⟩)
    _ (tendsto_err_asym p) fun a ha η hη0 hη _ => ?_
  obtain ⟨K₀, R, C, hC, hcon⟩ := construction_private (max D 1) (max_one_pos D) ha hη0 hη hp0 hp
  refine ⟨R, C, K₀, hC, fun K hK i S hS hne => ?_⟩
  have : Nonempty (V i) := ⟨hne.choose⟩
  obtain ⟨m, P, hm, hsys, hpr, hσ, -⟩ :=
    hcon (G i) (fun v => (hD i v).trans (le_max_left _ _)) K S hK hne hS
  have h1 := le_asymPrivRK hp0 hp hsys hpr
  exact ⟨m, hm, le_trans (le_of_eq (by ring))
    (hσ.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)))⟩

/-- The arrow under privacy is at most the arrow of the capacity theorem (`Δ_k = 0`). -/
theorem asymPrivBar_le_asymBar (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) :
    asymPrivBar G p ≤ asymBar G p := by
  rw [(arrow_privacy hD hp0 hp).2, (theorem7_asym hD hp0 hp).2]

end Family

end Irrev.Bridge
