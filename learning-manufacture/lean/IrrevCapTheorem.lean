import IrrevCapQuant
import IrrevCapExamples

/-!
# Theorem 1 of `capacity.tex`: the exact limits (7)

Assembly of the formalization of "How much irreversibility can local observations miss?"
(`capacity.tex`). For a family `𝒢` of finite graphs of maximum degree at most `D`, given as
`G i : SimpleGraph (V i)` for `i : ι`, and a flip rate `0 < p < 1/2`, Theorem 1 states

  `Ā / Γ = M̄ / C₁ = D̄ / C₁ = P̄_α / C_α = L̄ = θ(𝒢)`        (7)

for every order `0 < α ≤ ∞`, where `C_α = 1 - H_α(p)`, `Γ = (1/2 - p) log((1-p)/p)` and every
barred quantity follows convention (6): `F̄ = sup_{R < ∞} lim_{k → ∞} sup_{G ∈ 𝒢} F_{R,k}(G)`.

The quantities on one graph are those of `IrrevCapQuant` (`asymRK`, `memRK`, `entGapRK`, `predRK`,
`codeRK`); `θ(𝒢)` is `theta` of eq. (5) (`IrrevCapTheta`); convention (6) is `LimitConvention`:
the inner limits in `k` exist, and the value is the least upper bound of these limits over all
radii `R`. The barred quantities are defined below as `convBar` (`sup_R inf_k`), which is the
value of (6) once the limits are known to exist.

## Main results
* `theorem7_asym`, `theorem7_memory`, `theorem7_entropy`, `theorem7_prediction`, `theorem7_code`:
  each quantity satisfies convention (6) with value `c θ(𝒢)` for its constant `c`
  (`Γ`, `C₁`, `C₁`, `C_α`, `1`).
* `theorem7`: eq. (7) itself, in the form `F̄ / c = θ(𝒢)` for each quantity (`Γ > 0` and `C_α > 0`
  by `asymConst_pos` and `capAlpha_pos`).
* `theorem7_asym_coin`: "The first equality still holds if time asymmetry is maximized only over
  systems with coin records."
* `theorem7_code_parity`: "Linear parity checks alone attain the code limit, even though arbitrary
  predicates are allowed."
* `theorem7_pathGraph`: the hypotheses are satisfiable; on the family of paths all limits are `0`.

The proofs combine the finite upper bounds (`asymRK_le_upper` etc.), the construction on one graph
(`construction`) and the limit argument (`limitConvention_of_construction`).
-/

noncomputable section

open scoped ENNReal

namespace Irrev
namespace Cap

open Finset Filter Topology

/-! ## The constants -/

/-- `Γ = (1/2 - p) log₂((1-p)/p) > 0` for `0 < p < 1/2`. -/
theorem asymConst_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : 0 < Upper.asymConst p := by
  unfold Upper.asymConst Upper.logOdds
  refine mul_pos (by linarith) (Real.logb_pos one_lt_two ?_)
  rw [one_lt_div hp0]
  linarith

/-- `C_α = 1 - H_α(p) > 0` for `0 < p < 1/2` and every order `0 < α ≤ ∞`. -/
theorem capAlpha_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) :
    0 < capAlpha α p := by
  have hq : 0 < 1 - p := by linarith
  have hne : p ≠ 1 - p := fun h => by linarith
  have hm0 : p ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 hp0.le
  have hm1 : 1 - p ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 hq.le
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (1 - p) = 1 / 2 := by
    simp only [smul_eq_mul]; ring
  have htwo : ∀ a : ℝ, 2 * (1 / 2 : ℝ) ^ a = (2 : ℝ) ^ (1 - a) := fun a => by
    rw [Real.rpow_sub two_pos, Real.rpow_one, Real.div_rpow zero_le_one zero_le_two,
      Real.one_rpow]
    ring
  have hlog : ∀ a : ℝ, Real.logb 2 ((2 : ℝ) ^ (1 - a)) = 1 - a := fun a =>
    Real.logb_rpow two_pos (by norm_num)
  have hpos : ∀ a : ℝ, 0 < p ^ a + (1 - p) ^ a := fun a =>
    add_pos (Real.rpow_pos_of_pos hp0 a) (Real.rpow_pos_of_pos hq a)
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · rw [capAlpha_top hp.le]
    exact Real.logb_pos one_lt_two (by linarith)
  · have h1 : capAlpha 1 p = 1 - Real.binEntropy p / Real.log 2 := by
      have := Upper.binEntBits_eq p
      unfold Upper.binEntBits at this
      rw [capAlpha_one]
      linarith
    have h2 : Real.binEntropy p < Real.log 2 :=
      Real.binEntropy_lt_log_two.2 fun h => by rw [h] at hp; norm_num at hp
    rw [h1, sub_pos, div_lt_one (Real.log_pos one_lt_two)]
    exact h2
  · have hc := (Real.strictConcaveOn_rpow ha0 ha1).2 hm0 hm1 hne h12 h12 (by norm_num)
    rw [hmid] at hc
    simp only [smul_eq_mul] at hc
    have hS : p ^ a + (1 - p) ^ a < (2 : ℝ) ^ (1 - a) := by rw [← htwo]; linarith
    have h3 := Real.logb_lt_logb one_lt_two (hpos a) hS
    rw [hlog] at h3
    rw [capAlpha_ofReal_eq ha0 ha1.ne p, sub_pos, div_lt_one (by linarith)]
    exact h3
  · have hc := (strictConvexOn_rpow ha1).2 hm0 hm1 hne h12 h12 (by norm_num)
    rw [hmid] at hc
    simp only [smul_eq_mul] at hc
    have hS : (2 : ℝ) ^ (1 - a) < p ^ a + (1 - p) ^ a := by rw [← htwo]; linarith
    have h3 := Real.logb_lt_logb one_lt_two (by positivity) hS
    rw [hlog] at h3
    rw [capAlpha_ofReal_eq (by linarith) ha1.ne' p, sub_pos, div_lt_one_of_neg (by linarith)]
    exact h3

/-! ## The barred quantities of (7) -/

section Family

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) (p : ℝ)

/-- `Ā = sup_R lim_k sup_{G ∈ 𝒢} A_{R,k}(G)`: hidden time asymmetry, convention (6). -/
def asymBar : ℝ := convBar fun R k => familySup fun i => asymRK (G i) p R k

/-- The same as `asymBar`, maximized only over systems with coin records. -/
def asymCoinBar : ℝ := convBar fun R k => familySup fun i => asymCoinRK (G i) p R k

/-- `M̄`: hidden memory, convention (6). -/
def memBar : ℝ := convBar fun R k => familySup fun i => memRK (G i) p R k

/-- `D̄`: ambiguity of the entropy rate, convention (6). -/
def entBar : ℝ := convBar fun R k => familySup fun i => entGapRK (G i) p R k

/-- `P̄_α`: minimax prediction risk of order `α`, convention (6). -/
def predBar (α : ℝ≥0∞) : ℝ := convBar fun R k => familySup fun i => predRK (G i) p R k α

/-- `L̄`: local code rate, convention (6). -/
def codeBar : ℝ := convBar fun R k => familySup fun i => codeRK (G i) R k

/-- The same as `codeBar` for codes defined by parity checks. -/
def parityCodeBar : ℝ := convBar fun R k => familySup fun i => parityCodeRK (G i) R k

variable {G p} [∀ i, DecidableRel (G i).Adj] {D : ℕ}

theorem tendsto_err_id : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem tendsto_err_asym (p : ℝ) :
    Tendsto (fun η : ℝ => η + Upper.logOdds p * √(η * Real.log 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have : Continuous fun η : ℝ => η + Upper.logOdds p * √(η * Real.log 2 / 2) := by fun_prop
  simpa using this.tendsto 0

theorem max_one_pos (D : ℕ) : 0 < max D 1 := lt_of_lt_of_le one_pos (le_max_right _ _)

/-- **Theorem 1, hidden time asymmetry**: `Ā = Γ θ(𝒢)`, with the limits of convention (6). -/
theorem theorem7_asym (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) :
    LimitConvention (fun R k => familySup fun i => asymRK (G i) p R k)
      (Upper.asymConst p * theta G) ∧ asymBar G p = Upper.asymConst p * theta G := by
  refine limitConvention_of_construction (fun R k i => asymRK (G i) p R k)
    (Upper.asymConst_nonneg hp0 hp.le) (fun _ _ _ => asymRK_nonneg hp0 hp)
    (fun _ _ _ => asymRK_le_logb hp0 hp) (fun _ _ => asymRK_anti hp0 hp)
    (fun R => ⟨2 * ((D : ℝ) + 1) ^ R / (1 / 2 - p), div_nonneg (by positivity) (by linarith),
      (D + 1) ^ R, fun a ha k hk i => asymRK_le_upper hp0 hp (hD i) hk ha.le⟩)
    _ (tendsto_err_asym p) fun a ha η hη0 hη _ => ?_
  obtain ⟨K₀, R, C, hC, hcon⟩ := construction (max D 1) (max_one_pos D) ha hη0 hη hp0 hp
  refine ⟨R, C, K₀, hC, fun K hK i S hS hne => ?_⟩
  have : Nonempty (V i) := ⟨hne.choose⟩
  obtain ⟨m, P, -, hm, hsys, hcoin, hσ, -⟩ :=
    hcon (G i) (fun v => (hD i v).trans (le_max_left _ _)) K S hK hne hS
  have h1 := le_asymRK hp0 hp hsys hcoin.obsError_eq_zero
  exact ⟨m, hm, le_trans (le_of_eq (by ring))
    (hσ.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)))⟩

/-- **Theorem 1, coin records**: "The first equality still holds if time asymmetry is maximized
only over systems with coin records." -/
theorem theorem7_asym_coin (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) :
    LimitConvention (fun R k => familySup fun i => asymCoinRK (G i) p R k)
      (Upper.asymConst p * theta G) ∧ asymCoinBar G p = Upper.asymConst p * theta G := by
  refine limitConvention_of_construction (fun R k i => asymCoinRK (G i) p R k)
    (Upper.asymConst_nonneg hp0 hp.le) (fun _ _ _ => asymCoinRK_nonneg hp0 hp)
    (fun _ _ _ => asymCoinRK_le_logb hp0 hp) (fun _ _ => asymCoinRK_anti hp0 hp)
    (fun R => ⟨2 * ((D : ℝ) + 1) ^ R / (1 / 2 - p), div_nonneg (by positivity) (by linarith),
      (D + 1) ^ R, fun a ha k hk i =>
        (asymCoinRK_le_asymRK hp0 hp).trans (asymRK_le_upper hp0 hp (hD i) hk ha.le)⟩)
    _ (tendsto_err_asym p) fun a ha η hη0 hη _ => ?_
  obtain ⟨K₀, R, C, hC, hcon⟩ := construction (max D 1) (max_one_pos D) ha hη0 hη hp0 hp
  refine ⟨R, C, K₀, hC, fun K hK i S hS hne => ?_⟩
  have : Nonempty (V i) := ⟨hne.choose⟩
  obtain ⟨m, P, -, hm, hsys, hcoin, hσ, -⟩ :=
    hcon (G i) (fun v => (hD i v).trans (le_max_left _ _)) K S hK hne hS
  have h1 := le_asymCoinRK hp0 hp hsys hcoin
  exact ⟨m, hm, le_trans (le_of_eq (by ring))
    (hσ.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)))⟩

/-- **Theorem 1, hidden memory**: `M̄ = C₁ θ(𝒢)`, with the limits of convention (6). -/
theorem theorem7_memory (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) :
    LimitConvention (fun R k => familySup fun i => memRK (G i) p R k)
      (capAlpha 1 p * theta G) ∧ memBar G p = capAlpha 1 p * theta G := by
  refine limitConvention_of_construction (fun R k i => memRK (G i) p R k)
    (capAlpha_nonneg hp0.le (by linarith) one_ne_zero) (fun _ _ _ => memRK_nonneg hp0 hp)
    (fun _ _ _ => memRK_le_one hp0 hp) (fun _ _ => memRK_anti hp0 hp)
    (fun R => ⟨2 * ((D : ℝ) + 1) ^ R, by positivity, 1, fun a ha k hk i =>
      memRK_le_upper hp0 hp (hD i) hk ha.le⟩)
    _ tendsto_err_id fun a ha η hη0 hη _ => ?_
  obtain ⟨K₀, R, C, hC, hcon⟩ := construction (max D 1) (max_one_pos D) ha hη0 hη hp0 hp
  refine ⟨R, C, K₀, hC, fun K hK i S hS hne => ?_⟩
  have : Nonempty (V i) := ⟨hne.choose⟩
  obtain ⟨m, P, -, hm, hsys, hcoin, -, hm1, -⟩ :=
    hcon (G i) (fun v => (hD i v).trans (le_max_left _ _)) K S hK hne hS
  have h1 := le_memRK hp0 hp hsys hcoin
  exact ⟨m, hm, hm1.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))⟩

/-- **Theorem 1, ambiguity of the entropy rate**: `D̄ = C₁ θ(𝒢)`, with the limits of
convention (6). -/
theorem theorem7_entropy (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) :
    LimitConvention (fun R k => familySup fun i => entGapRK (G i) p R k)
      (capAlpha 1 p * theta G) ∧ entBar G p = capAlpha 1 p * theta G := by
  refine limitConvention_of_construction (fun R k i => entGapRK (G i) p R k)
    (capAlpha_nonneg hp0.le (by linarith) one_ne_zero) (fun _ _ _ => entGapRK_nonneg hp0 hp)
    (fun _ _ _ => entGapRK_le_one hp0 hp) (fun _ _ => entGapRK_anti hp0 hp)
    (fun R => ⟨2 * ((D : ℝ) + 1) ^ R, by positivity, 1, fun a ha k hk i =>
      entGapRK_le_upper hp0 hp (hD i) hk ha.le⟩)
    _ tendsto_err_id fun a ha η hη0 hη _ => ?_
  obtain ⟨K₀, R, C, hC, hcon⟩ := construction (max D 1) (max_one_pos D) ha hη0 hη hp0 hp
  refine ⟨R, C, K₀, hC, fun K hK i S hS hne => ?_⟩
  have : Nonempty (V i) := ⟨hne.choose⟩
  obtain ⟨m, P, -, hm, hsys, hcoin, -, hm1, hmh, -⟩ :=
    hcon (G i) (fun v => (hD i v).trans (le_max_left _ _)) K S hK hne hS
  have h1 := le_entGapRK hsys (Upper.isFlipSystem_coin (G i) R hp0.le (by linarith))
    hcoin.localData_eq
  rw [entropyRate_coin] at h1
  have h2 : Upper.memoryRate P uniformLaw ≤ |entropyRate P uniformLaw - 1| := by
    rw [abs_sub_comm, ← hmh]
    exact le_abs_self _
  exact ⟨m, hm, hm1.trans (mul_le_mul_of_nonneg_left (h2.trans h1) (Nat.cast_nonneg _))⟩

/-- **Theorem 1, minimax prediction**: `P̄_α = C_α θ(𝒢)` for every order `0 < α ≤ ∞`, with the
limits of convention (6). -/
theorem theorem7_prediction [∀ i, Nonempty (V i)] (hD : ∀ i, MaxDegreeLE (G i) D)
    (hp0 : 0 < p) (hp : p < 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) :
    LimitConvention (fun R k => familySup fun i => predRK (G i) p R k α)
      (capAlpha α p * theta G) ∧ predBar G p α = capAlpha α p * theta G := by
  refine limitConvention_of_construction (fun R k i => predRK (G i) p R k α)
    (capAlpha_nonneg hp0.le (by linarith) hα) (fun _ _ _ => predRK_nonneg)
    (fun _ _ _ => predRK_le_one hα) (fun _ _ => predRK_anti hα)
    (fun R => ⟨2 * ((D : ℝ) + 1) ^ R, by positivity, 1, fun a ha k hk i =>
      predRK_le_upper hα hp0 hp (hD i) hk ha.le⟩)
    _ tendsto_err_id fun a ha η hη0 hη _ => ?_
  obtain ⟨K₀, R, C, hC, hcon⟩ := construction (max D 1) (max_one_pos D) ha hη0 hη hp0 hp
  refine ⟨R, C, K₀, hC, fun K hK i S hS hne => ?_⟩
  obtain ⟨m, _, -, hm, -, -, -, -, -, hpred, -⟩ :=
    hcon (G i) (fun v => (hD i v).trans (le_max_left _ _)) K S hK hne hS
  have hn : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast Fintype.card_pos
  have h1 := mul_le_mul_of_nonneg_left (le_predRK hα (hpred α hα)) hn.le
  refine ⟨m, hm, le_trans (le_of_eq ?_) h1⟩
  field_simp

/-- **Theorem 1, local code rate**: `L̄ = θ(𝒢)`, with the limits of convention (6). -/
theorem theorem7_code [∀ i, Nonempty (V i)] (hD : ∀ i, MaxDegreeLE (G i) D) :
    LimitConvention (fun R k => familySup fun i => codeRK (G i) R k) (1 * theta G) ∧
      codeBar G = 1 * theta G := by
  refine limitConvention_of_construction (fun R k i => codeRK (G i) R k) zero_le_one
    (fun _ _ _ => codeRK_nonneg) (fun _ _ _ => codeRK_le_one) (fun _ _ => codeRK_anti)
    (fun R => ⟨2 * ((D : ℝ) + 1) ^ R, by positivity, 1, fun a ha k hk i =>
      codeRK_le_upper (hD i) hk ha.le⟩)
    _ tendsto_err_id fun a ha η hη0 hη _ => ?_
  obtain ⟨K₀, R, C, hC, hcon⟩ := construction (max D 1) (max_one_pos D) ha hη0 hη
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  refine ⟨R, C, K₀, hC, fun K hK i S hS hne => ?_⟩
  obtain ⟨m, _, Cd, hm, -, -, -, -, -, -, h0, hpar, hdist, hcard⟩ :=
    hcon (G i) (fun v => (hD i v).trans (le_max_left _ _)) K S hK hne hS
  have hn : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast Fintype.card_pos
  have h1 := le_codeRK ⟨_, h0⟩ hpar.isCheckCode hdist
  exact ⟨m, hm, hcard.trans ((div_le_iff₀' hn).1 h1)⟩

/-- **Theorem 1, parity checks**: "Linear parity checks alone attain the code limit, even though
arbitrary predicates are allowed": the code rate over parity-check codes is also `θ(𝒢)`. -/
theorem theorem7_code_parity [∀ i, Nonempty (V i)] (hD : ∀ i, MaxDegreeLE (G i) D) :
    LimitConvention (fun R k => familySup fun i => parityCodeRK (G i) R k) (1 * theta G) ∧
      parityCodeBar G = 1 * theta G := by
  refine limitConvention_of_construction (fun R k i => parityCodeRK (G i) R k) zero_le_one
    (fun _ _ _ => parityCodeRK_nonneg) (fun _ _ _ => parityCodeRK_le_one)
    (fun _ _ => parityCodeRK_anti)
    (fun R => ⟨2 * ((D : ℝ) + 1) ^ R, by positivity, 1, fun a ha k hk i =>
      parityCodeRK_le_codeRK.trans (codeRK_le_upper (hD i) hk ha.le)⟩)
    _ tendsto_err_id fun a ha η hη0 hη _ => ?_
  obtain ⟨K₀, R, C, hC, hcon⟩ := construction (max D 1) (max_one_pos D) ha hη0 hη
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  refine ⟨R, C, K₀, hC, fun K hK i S hS hne => ?_⟩
  obtain ⟨m, _, Cd, hm, -, -, -, -, -, -, h0, hpar, hdist, hcard⟩ :=
    hcon (G i) (fun v => (hD i v).trans (le_max_left _ _)) K S hK hne hS
  have hn : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast Fintype.card_pos
  have h1 := le_parityCodeRK ⟨_, h0⟩ hpar hdist
  exact ⟨m, hm, hcard.trans ((div_le_iff₀' hn).1 h1)⟩

/-- **Theorem 1, eq. (7)**: for a family of finite nonempty graphs of maximum degree at most `D`,
a flip rate `0 < p < 1/2` and every order `0 < α ≤ ∞`,
`Ā / Γ = M̄ / C₁ = D̄ / C₁ = P̄_α / C_α = L̄ = θ(𝒢)`, every barred quantity following
convention (6) (the limits exist: `theorem7_asym` etc.). -/
theorem theorem7 [∀ i, Nonempty (V i)] (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    asymBar G p / Upper.asymConst p = theta G ∧
      memBar G p / capAlpha 1 p = theta G ∧
      entBar G p / capAlpha 1 p = theta G ∧
      (∀ α : ℝ≥0∞, α ≠ 0 → predBar G p α / capAlpha α p = theta G) ∧
      codeBar G = theta G := by
  refine ⟨?_, ?_, ?_, fun α hα => ?_, ?_⟩
  · rw [(theorem7_asym hD hp0 hp).2, mul_div_cancel_left₀ _ (asymConst_pos hp0 hp).ne']
  · rw [(theorem7_memory hD hp0 hp).2,
      mul_div_cancel_left₀ _ (capAlpha_pos hp0 hp one_ne_zero).ne']
  · rw [(theorem7_entropy hD hp0 hp).2,
      mul_div_cancel_left₀ _ (capAlpha_pos hp0 hp one_ne_zero).ne']
  · rw [(theorem7_prediction hD hp0 hp hα).2, mul_div_cancel_left₀ _ (capAlpha_pos hp0 hp hα).ne']
  · rw [(theorem7_code hD).2, one_mul]

/-- The two further statements of Theorem 1 in the same form: time asymmetry over systems with
coin records, and parity-check codes. -/
theorem theorem7_remarks [∀ i, Nonempty (V i)] (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    asymCoinBar G p / Upper.asymConst p = theta G ∧ parityCodeBar G = theta G := by
  refine ⟨?_, ?_⟩
  · rw [(theorem7_asym_coin hD hp0 hp).2, mul_div_cancel_left₀ _ (asymConst_pos hp0 hp).ne']
  · rw [(theorem7_code_parity hD).2, one_mul]

end Family

/-! ## Non-vacuity: the family of paths -/

section Paths

/-- The paths with `m + 1` vertices, `m ∈ ℕ`, have `θ = 0`. -/
theorem theta_pathGraph_succ : theta (fun m : ℕ => SimpleGraph.pathGraph (m + 1)) = 0 := by
  refine le_antisymm (theta_le_of_forall fun a ha => ⟨⌈1 / a⌉₊ + 1, ?_⟩) theta_nonneg
  have haK : 1 < a * (⌈1 / a⌉₊ + 1 : ℕ) := by
    have h1 : 1 / a < (⌈1 / a⌉₊ + 1 : ℕ) := by
      calc 1 / a ≤ ⌈1 / a⌉₊ := Nat.le_ceil _
        _ < (⌈1 / a⌉₊ + 1 : ℕ) := by push_cast; linarith
    rwa [div_lt_iff₀ ha, mul_comm] at h1
  exact supSAK_le le_rfl fun m => (sAK_pathGraph haK).le

/-- The hypotheses of Theorem 1 are satisfiable: on the family of paths (maximum degree `2`,
nonempty) and for `0 < p < 1/2`, every limit of (7) and of the two remarks is `0`. -/
theorem theorem7_pathGraph {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    let G := fun m : ℕ => SimpleGraph.pathGraph (m + 1)
    asymBar G p = 0 ∧ asymCoinBar G p = 0 ∧ memBar G p = 0 ∧ entBar G p = 0 ∧
      (∀ α : ℝ≥0∞, α ≠ 0 → predBar G p α = 0) ∧ codeBar G = 0 ∧ parityCodeBar G = 0 := by
  intro G
  have hD : ∀ m, MaxDegreeLE (G m) 2 := fun m v => pathGraph_degree_le (m + 1) v
  have hθ : theta G = 0 := theta_pathGraph_succ
  refine ⟨?_, ?_, ?_, ?_, fun α hα => ?_, ?_, ?_⟩
  · rw [(theorem7_asym hD hp0 hp).2, hθ, mul_zero]
  · rw [(theorem7_asym_coin hD hp0 hp).2, hθ, mul_zero]
  · rw [(theorem7_memory hD hp0 hp).2, hθ, mul_zero]
  · rw [(theorem7_entropy hD hp0 hp).2, hθ, mul_zero]
  · rw [(theorem7_prediction hD hp0 hp hα).2, hθ, mul_zero]
  · rw [(theorem7_code hD).2, hθ, mul_zero]
  · rw [(theorem7_code_parity hD).2, hθ, mul_zero]

end Paths

end Cap
end Irrev
