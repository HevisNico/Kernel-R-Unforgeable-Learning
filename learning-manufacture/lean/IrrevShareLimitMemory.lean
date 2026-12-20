import IrrevShareLimitLemma3
import IrrevCapTheorem

/-!
# Theorem 1 for memory and ambiguity: sufficiency of `b_k = o(k)`

"When does shared randomness change what a graph can hide?", section "Which budgets preserve the
geometric answer?" (Theorem 1, the entries `o(k)` of the row `M, A, D, P_1` in the columns "Fair
bits" and `H_β, 0 < β ≤ 1`) and the boxed paragraph after Lemma 4:

> For `β ≤ 1`, `H(S) ≤ H_β(S)`, so (total) suffices when `b_k = o(k)`. [...] The bit budget
> implies `H(S) ≤ b_k`.
>
> Use `K = k` and merge blocks. For fixed `R, a` the excess `T/n` vanishes uniformly. Apply (cut),
> then let `a` decrease to zero and take the supremum over finite `R`. This proves the claimed
> sufficiency for `M, D, P_1`.

On one graph, Lemma 3 with the merged partition (`lemma2_merged`, `memoryRate_le_kept`) gives,
for every budget forcing `H(S) ≤ b`,
`M_{R,k}(G) ≤ C_1 (s_{a,k}(G) + 2 (D+1)^R a) + 2b/k` (`memSh_le_merged`), and the same for the
ambiguity `D_{R,k}(G)` (`gapSh_le_merged`). In the other direction every system of model (1) is a
shared system with the one-point signal (`isSharedSystem_of_isFlipSystem`), so
`memRK ≤ memSh` and `entGapRK ≤ gapSh`, and Theorem 1 of the base paper
(`Cap.theorem7_memory`, `Cap.theorem7_entropy`) gives the lower bound of the limit.

Convention (limits) of the paper is `F = sup_{R < ∞} limsup_{k → ∞} sup_{G ∈ 𝒢} F_{R,k}(G)`; the
results are stated, as `IrrevShareMomentLimit.proposition13`, as least upper bounds over `R` of the
inner `limsup`s, and the same with `liminf`. The budget `B k` may depend on `k` arbitrarily
("Budgets may oscillate"); the hypotheses are that it forces `H(S) ≤ b_k` with `b_k = o(k)`, and
that it allows a constant signal.

## Main results
* `shannon_le_renyiEnt`: `H(μ) ≤ H_β(μ)` for `0 < β ≤ 1`; `shannon_le_of_renyiBudget`,
  `shannon_le_of_bitBudget'`: the entropy budgets of order `β ≤ 1` and the bit budget force
  `H(S) ≤ b`.
* `memRK_le_memSh`, `entGapRK_le_gapSh`: ignoring the signal.
* `memSh_le_merged`, `gapSh_le_merged`: the upper bounds on one graph.
* `isLUB_limsup_of_bounds`: the limit argument.
* `theorem1_memory`, `theorem1_ambiguity`: **Theorem 1, sufficiency for `M` and `D`**: for every
  family of maximum degree at most `D`, `0 < p < 1/2` and budgets forcing `H(S) ≤ b_k = o(k)`,
  `sup_R limsup_k sup_G M_{R,k}(G) = C_1 θ` and the same for `D_{R,k}`.
* `theorem1_bits`, `theorem1_renyi`: the columns "Fair bits" and `H_β, 0 < β ≤ 1`.
-/

noncomputable section

namespace Irrev.Share.Limit

open Finset Filter Topology Real Irrev Irrev.Cap Irrev.Cap.Upper
open scoped ENNReal

/-! ## Entropy budgets of order at most one -/

section Budgets

variable {Ω : Type*} [Fintype Ω]

/-- `H(μ) ≤ H_β(μ)` for every order `0 < β ≤ 1`. -/
theorem shannon_le_renyiEnt {μ : Ω → ℝ} (hμ : IsLaw μ) {β : ℝ≥0∞} (hβ0 : β ≠ 0)
    (hβ1 : β ≤ 1) : shannon μ ≤ renyiEnt β μ := by
  rcases order_cases hβ0 with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · simp at hβ1
  · rw [renyiEnt_one]
  · rw [renyiEnt_ofReal ha0 ha1.ne]
    have hS := Mix.logSum_le hμ.nonneg (q := fun y => μ y ^ a)
      (fun y => rpow_nonneg (hμ.nonneg y) a) (fun y hy => rpow_pos_of_pos hy a)
    rw [hμ.sum_eq_one, one_mul, one_div, logb_inv] at hS
    have e : ∀ y, μ y * logb 2 (μ y / μ y ^ a) = (1 - a) * (μ y * logb 2 (μ y)) := by
      intro y
      rcases (hμ.nonneg y).eq_or_lt with h | h
      · rw [← h]; simp
      · have key : μ y / μ y ^ a = μ y ^ (1 - a) := by rw [rpow_sub h, rpow_one]
        rw [key, logb_rpow_eq_mul_logb_of_pos h]
        ring
    simp only [e, ← mul_sum] at hS
    have ha : 0 < 1 - a := by linarith
    rw [le_inv_mul_iff₀ ha, shannon, entSum, mul_neg]
    linarith
  · rw [ENNReal.ofReal_le_one] at hβ1
    linarith

/-- An entropy budget of order `0 < β ≤ 1` forces `H(S) ≤ b`. -/
theorem shannon_le_of_renyiBudget {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) {b : ℝ} {N : ℕ}
    {w : Fin N → ℝ} (hw : IsLaw w) (hB : renyiBudget β b N w) : shannon w ≤ b :=
  (shannon_le_renyiEnt hw hβ0 hβ1).trans hB

/-- The bit budget forces `H(S) ≤ b` for `b ≥ 0`. -/
theorem shannon_le_of_bitBudget' {b : ℝ} (hb : 0 ≤ b) {N : ℕ} {w : Fin N → ℝ} (hw : IsLaw w)
    (hB : bitBudget b N w) : shannon w ≤ b :=
  (Mix.shannon_le_of_bitBudget hB hw).trans (Nat.floor_le hb)

end Budgets

/-! ## Memory and ambiguity on one graph -/

section OneGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R k : ℕ} {p : ℝ}
  {B : SignalBudget} {P : Config V → Config V → ℝ} {ρ : Config V → ℝ}

theorem capAlpha_one_eq_capOne (p : ℝ) : capAlpha 1 p = capOne p := by
  rw [capAlpha_one, capOne, binEntBits_eq]
  ring

theorem capOne_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ capOne p := by
  rw [← capAlpha_one_eq_capOne]
  exact capAlpha_nonneg hp0 hp1 one_ne_zero

theorem shared_stationary' (h : IsSharedSystem G R p B P ρ) : IsStationary P ρ := by
  obtain ⟨-, -, -, -, -, -, -, hst⟩ := h
  exact hst

/-- `m_1 ≤ 1` for every shared system with `0 < p < 1`. -/
theorem memoryRate_shared_le_one (hp0 : 0 < p) (hp1 : p < 1) (h : IsSharedSystem G R p B P ρ) :
    memoryRate P ρ ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := h.row
  have hρ := shared_stationary' h
  unfold memoryRate
  rw [mutualInfo_eq hρ (h.pos hp0 hp1)]
  have h1 := outEntropy_le hρ
  have h2 := condEntropy_nonneg hρ hnn hsum
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast hn)]
    linarith

/-- `0 ≤ h ≤ 1` for every shared system. -/
theorem entropyRate_shared_mem (h : IsSharedSystem G R p B P ρ) :
    0 ≤ entropyRate P ρ ∧ entropyRate P ρ ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := h.row
  have hρ := shared_stationary' h
  unfold entropyRate
  refine ⟨div_nonneg (condEntropy_nonneg hρ hnn hsum) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast hn)]
    exact condEntropy_le_card hρ hnn hsum

section Mem

variable (hp0 : 0 < p) (hp : p < 1 / 2)
include hp0 hp

theorem bddAbove_memSh : BddAbove {m₁ | ∃ P ρ, IsSharedSystem G R p B P ρ ∧
    CoinRecords k P ρ ∧ memoryRate P ρ = m₁} :=
  ⟨1, by rintro _ ⟨P, ρ, h, -, rfl⟩; exact memoryRate_shared_le_one hp0 (by linarith) h⟩

theorem coin_mem_memSh (hB1 : B 1 pointLaw) : (0 : ℝ) ∈ {m₁ | ∃ P ρ,
    IsSharedSystem G R p B P ρ ∧ CoinRecords k P ρ ∧ memoryRate P ρ = m₁} :=
  ⟨_, _, isSharedSystem_of_isFlipSystem (isFlipSystem_coin G R hp0.le (by linarith)) hB1,
    coinRecords_coin k, memoryRate_coin⟩

theorem memSh_nonneg (hB1 : B 1 pointLaw) : 0 ≤ memSh G p B R k :=
  le_csSup (bddAbove_memSh hp0 hp) (coin_mem_memSh hp0 hp hB1)

theorem memSh_le_one (hB1 : B 1 pointLaw) : memSh G p B R k ≤ 1 :=
  csSup_le ⟨0, coin_mem_memSh hp0 hp hB1⟩ fun _ ⟨_, _, h, _, hm⟩ =>
    hm ▸ memoryRate_shared_le_one hp0 (by linarith) h

/-- **Ignoring the signal**: `M_{R,k}(G)` of model (1) is at most its value under every budget
allowing a constant signal. -/
theorem memRK_le_memSh (hB1 : B 1 pointLaw) : memRK G p R k ≤ memSh G p B R k :=
  csSup_le ⟨0, coin_mem_mem hp0 hp⟩ fun _ ⟨P, ρ, h, hc, hm⟩ =>
    le_csSup (bddAbove_memSh hp0 hp) ⟨P, ρ, isSharedSystem_of_isFlipSystem h hB1, hc, hm⟩

/-- **Memory on one graph.** Under a budget forcing `H(S) ≤ b` and allowing a constant signal,
for `k ≥ 1` and `a ≥ 0`: `M_{R,k}(G) ≤ C_1 (s_{a,k}(G) + 2 (D+1)^R a) + 2b/k`. -/
theorem memSh_le_merged [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) (hk : 1 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) {b : ℝ} (hb : 0 ≤ b)
    (hBH : ∀ (N : ℕ) (w : Fin N → ℝ), IsLaw w → B N w → shannon w ≤ b) (hB1 : B 1 pointLaw) :
    memSh G p B R k ≤ capOne p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) + 2 * b / k := by
  obtain ⟨c, S, hrem, -, hr, hM⟩ := lemma2_merged (R := R) hD ha hk
  refine csSup_le ⟨0, coin_mem_memSh hp0 hp hB1⟩ fun _ ⟨P, ρ, h, hc, hm⟩ => ?_
  rw [← hm]
  refine (memoryRate_le_kept hrem hp0 hp.le hBH h hc).trans ?_
  have hC1 := capOne_nonneg hp0.le (by linarith : p ≤ 1)
  have hX : 0 ≤ sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a :=
    add_nonneg (sAK_nonneg (G := G) a k) (by positivity)
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
  have h1 := mul_le_mul_of_nonneg_left hM hC1
  have h2 := mul_le_mul_of_nonneg_right hr hb
  have e : (capOne p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) + 2 * b / k) *
      Fintype.card V = capOne p * ((sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) * Fintype.card V) +
        2 * Fintype.card V / k * b := by ring
  rw [e]
  linarith

end Mem

section Gap

variable (hp0 : 0 < p) (hp : p < 1 / 2)
include hp0 hp

omit hp0 hp in
theorem bddAbove_gapSh : BddAbove {d | ∃ P₁ ρ₁ P₂ ρ₂, IsSharedSystem G R p B P₁ ρ₁ ∧
    IsSharedSystem G R p B P₂ ρ₂ ∧ localData k P₁ ρ₁ = localData k P₂ ρ₂ ∧
    |entropyRate P₁ ρ₁ - entropyRate P₂ ρ₂| = d} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨P₁, ρ₁, P₂, ρ₂, h₁, h₂, -, rfl⟩
  have e₁ := entropyRate_shared_mem h₁
  have e₂ := entropyRate_shared_mem h₂
  rw [abs_le]
  constructor <;> linarith

theorem coin_mem_gapSh (hB1 : B 1 pointLaw) : (0 : ℝ) ∈ {d | ∃ P₁ ρ₁ P₂ ρ₂,
    IsSharedSystem G R p B P₁ ρ₁ ∧ IsSharedSystem G R p B P₂ ρ₂ ∧
    localData k P₁ ρ₁ = localData k P₂ ρ₂ ∧ |entropyRate P₁ ρ₁ - entropyRate P₂ ρ₂| = d} := by
  have h := isSharedSystem_of_isFlipSystem (isFlipSystem_coin G R hp0.le (by linarith)) hB1
  exact ⟨_, _, _, _, h, h, rfl, by simp⟩

theorem gapSh_nonneg (hB1 : B 1 pointLaw) : 0 ≤ gapSh G p B R k :=
  le_csSup bddAbove_gapSh (coin_mem_gapSh hp0 hp hB1)

theorem gapSh_le_one (hB1 : B 1 pointLaw) : gapSh G p B R k ≤ 1 := by
  refine csSup_le ⟨0, coin_mem_gapSh hp0 hp hB1⟩ ?_
  rintro _ ⟨P₁, ρ₁, P₂, ρ₂, h₁, h₂, -, rfl⟩
  have e₁ := entropyRate_shared_mem h₁
  have e₂ := entropyRate_shared_mem h₂
  rw [abs_le]
  constructor <;> linarith

/-- **Ignoring the signal**: `D_{R,k}(G)` of model (1) is at most its value under every budget
allowing a constant signal. -/
theorem entGapRK_le_gapSh (hB1 : B 1 pointLaw) : entGapRK G p R k ≤ gapSh G p B R k :=
  csSup_le ⟨0, coin_mem_entGap hp0 hp⟩ fun _ ⟨P₁, ρ₁, P₂, ρ₂, h₁, h₂, heq, hd⟩ =>
    le_csSup bddAbove_gapSh ⟨P₁, ρ₁, P₂, ρ₂, isSharedSystem_of_isFlipSystem h₁ hB1,
      isSharedSystem_of_isFlipSystem h₂ hB1, heq, hd⟩

/-- **Ambiguity on one graph.** Under a budget forcing `H(S) ≤ b` and allowing a constant signal,
for `k ≥ 1` and `a ≥ 0`: `D_{R,k}(G) ≤ C_1 (s_{a,k}(G) + 2 (D+1)^R a) + 2b/k`. -/
theorem gapSh_le_merged [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) (hk : 1 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) {b : ℝ} (hb : 0 ≤ b)
    (hBH : ∀ (N : ℕ) (w : Fin N → ℝ), IsLaw w → B N w → shannon w ≤ b) (hB1 : B 1 pointLaw) :
    gapSh G p B R k ≤ capOne p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) + 2 * b / k := by
  obtain ⟨c, S, hrem, -, hr, hM⟩ := lemma2_merged (R := R) hD ha hk
  refine csSup_le ⟨0, coin_mem_gapSh hp0 hp hB1⟩
    fun _ ⟨P₁, ρ₁, P₂, ρ₂, h₁, h₂, heq, hd⟩ => ?_
  rw [← hd]
  refine (entropyRate_gap_le_kept hrem hp0 hp.le hBH h₁ h₂ heq).trans ?_
  have hC1 := capOne_nonneg hp0.le (by linarith : p ≤ 1)
  have hX : 0 ≤ sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a :=
    add_nonneg (sAK_nonneg (G := G) a k) (by positivity)
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
  have h1 := mul_le_mul_of_nonneg_left hM hC1
  have h2 := mul_le_mul_of_nonneg_right hr hb
  have e : (capOne p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) + 2 * b / k) *
      Fintype.card V = capOne p * ((sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) * Fintype.card V) +
        2 * Fintype.card V / k * b := by ring
  rw [e]
  linarith

end Gap

end OneGraph

/-! ## The limit -/

section Limit

/-- **The limit argument.** If `l R ≤ g R k ≤ 1`, `g ≥ 0`, the `l R` have least upper bound `L`,
and for every `R` and `ε > 0` eventually `g R k ≤ L + ε`, then
`sup_R limsup_k g R k = sup_R liminf_k g R k = L`. -/
theorem isLUB_limsup_of_bounds {g : ℕ → ℕ → ℝ} {l : ℕ → ℝ} {L : ℝ}
    (hl : IsLUB (Set.range l) L) (hlow : ∀ R k, l R ≤ g R k) (hg0 : ∀ R k, 0 ≤ g R k)
    (hg1 : ∀ R k, g R k ≤ 1) (hup : ∀ R, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, g R k ≤ L + ε) :
    IsLUB (Set.range fun R => limsup (g R) atTop) L ∧
      IsLUB (Set.range fun R => liminf (g R) atTop) L := by
  have hbdd : ∀ R, IsBoundedUnder (· ≤ ·) atTop (g R) := fun R => isBoundedUnder_of ⟨1, hg1 R⟩
  have hbdd' : ∀ R, IsBoundedUnder (· ≥ ·) atTop (g R) := fun R => isBoundedUnder_of ⟨0, hg0 R⟩
  have hlo : ∀ R, l R ≤ liminf (g R) atTop := fun R =>
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (hg1 R)) (Eventually.of_forall (hlow R))
  have hinf_sup : ∀ R, liminf (g R) atTop ≤ limsup (g R) atTop := fun R =>
    liminf_le_limsup (hbdd R) (hbdd' R)
  have hsup : ∀ R, limsup (g R) atTop ≤ L := fun R =>
    le_of_forall_pos_le_add fun ε hε =>
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop (hg0 R)) (hup R ε hε)
  refine ⟨⟨?_, fun b hb => ?_⟩, ⟨?_, fun b hb => ?_⟩⟩
  · rintro _ ⟨R, rfl⟩
    exact hsup R
  · refine hl.2 ?_
    rintro _ ⟨R, rfl⟩
    exact ((hlo R).trans (hinf_sup R)).trans (hb ⟨R, rfl⟩)
  · rintro _ ⟨R, rfl⟩
    exact (hinf_sup R).trans (hsup R)
  · refine hl.2 ?_
    rintro _ ⟨R, rfl⟩
    exact (hlo R).trans (hb ⟨R, rfl⟩)

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj] {D : ℕ}

/-- The eventual upper bound: a quantity bounded on every graph by
`c (s_{a,k}(G) + 2 (D+1)^R a) + 2 b_k / k` with `b_k = o(k)` is eventually at most `c θ + ε`. -/
theorem eventually_familySup_le {F : ℕ → ℕ → ι → ℝ} {c : ℝ} (hc : 0 ≤ c) {b : ℕ → ℝ}
    (hbo : b =o[atTop] fun k => (k : ℝ))
    (hF : ∀ R k, 1 ≤ k → ∀ a : ℝ, 0 < a → ∀ i,
      F R k i ≤ c * (sAK (G i) a k + 2 * ((D : ℝ) + 1) ^ R * a) + 2 * b k / k)
    (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, familySup (F R k) ≤ c * theta G + ε := by
  set v : ℝ := 2 * ((D : ℝ) + 1) ^ R with hv
  have hv0 : 0 ≤ v := by positivity
  set δ : ℝ := ε / (3 * (c + 1)) with hδ
  set a : ℝ := ε / (3 * (c * v + 1)) with ha
  have hδ0 : 0 < δ := by positivity
  have ha0 : 0 < a := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (thetaInner G a) hδ0)
  have hθ := thetaInner_le_theta (G := G) ha0
  have hθ0 := theta_nonneg (G := G)
  filter_upwards [eventually_ge_atTop (max K₀ 1), hbo.def (half_pos hδ0)] with k hk hbk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hb : 2 * b k / k ≤ δ := by
    rw [div_le_iff₀ hkpos]
    simp only [Real.norm_natCast] at hbk
    linarith [le_abs_self (b k), (Real.norm_eq_abs (b k)) ▸ hbk]
  have e1 : (c + 1) * δ = ε / 3 := by
    rw [hδ]
    field_simp
  have e2 : c * v * a ≤ ε / 3 := by
    rw [ha, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hc hv0]
  refine familySup_le (by positivity) fun i => (hF R k hk1 a ha0 i).trans ?_
  have h1 := sAK_anti_K (G := G i) a ((le_max_left _ _).trans hk)
  have h2 := le_supSAK (G := G) a K₀ i
  have hs : sAK (G i) a k ≤ theta G + δ := by linarith
  have h3 := mul_le_mul_of_nonneg_left hs hc
  nlinarith

variable {p : ℝ}

/-- **Theorem 1, hidden memory, sufficiency.** For a family of graphs of maximum degree at most
`D`, `0 < p < 1/2`, and budgets `B k` that allow a constant signal and force `H(S) ≤ b_k` with
`b_k = o(k)`: `sup_R limsup_k sup_G M_{R,k}(G) = C_1 θ(𝒢)` (as least upper bounds over `R`), and
the same with `liminf`. -/
theorem theorem1_memory (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    {B : ℕ → SignalBudget} {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hBH : ∀ k (N : ℕ) (w : Fin N → ℝ), IsLaw w → B k N w → shannon w ≤ b k)
    (hB1 : ∀ k, B k 1 pointLaw) (hbo : b =o[atTop] fun k => (k : ℝ)) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        memSh (G i) p (B k) R k) atTop) (capOne p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        memSh (G i) p (B k) R k) atTop) (capOne p * theta G) := by
  obtain ⟨⟨l, hl, hlub⟩, -⟩ := Cap.theorem7_memory hD hp0 hp
  rw [capAlpha_one_eq_capOne] at hlub
  have hanti : ∀ R, Antitone fun k => familySup fun i => memRK (G i) p R k := fun R k k' hk =>
    familySup_le (familySup_nonneg fun i => memRK_nonneg hp0 hp) fun i =>
      (memRK_anti hp0 hp hk).trans (le_familySup (fun i => memRK_le_one hp0 hp) i)
  refine isLUB_limsup_of_bounds hlub (fun R k => ?_)
    (fun R k => familySup_nonneg fun i => memSh_nonneg hp0 hp (hB1 k))
    (fun R k => familySup_le zero_le_one fun i => memSh_le_one hp0 hp (hB1 k))
    (eventually_familySup_le (capOne_nonneg hp0.le (by linarith)) hbo
      fun R k hk a ha i => memSh_le_merged hp0 hp (hD i) hk ha.le (hb0 k) (hBH k) (hB1 k))
  exact ((hanti R).le_of_tendsto (hl R) k).trans (familySup_le
    (familySup_nonneg fun i => memSh_nonneg hp0 hp (hB1 k)) fun i =>
      (memRK_le_memSh hp0 hp (hB1 k)).trans
        (le_familySup (fun i => memSh_le_one hp0 hp (hB1 k)) i))

/-- **Theorem 1, ambiguity of the entropy rate, sufficiency.** Under the hypotheses of
`theorem1_memory`, `sup_R limsup_k sup_G D_{R,k}(G) = C_1 θ(𝒢)`, and the same with `liminf`. -/
theorem theorem1_ambiguity (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    {B : ℕ → SignalBudget} {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hBH : ∀ k (N : ℕ) (w : Fin N → ℝ), IsLaw w → B k N w → shannon w ≤ b k)
    (hB1 : ∀ k, B k 1 pointLaw) (hbo : b =o[atTop] fun k => (k : ℝ)) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        gapSh (G i) p (B k) R k) atTop) (capOne p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        gapSh (G i) p (B k) R k) atTop) (capOne p * theta G) := by
  obtain ⟨⟨l, hl, hlub⟩, -⟩ := Cap.theorem7_entropy hD hp0 hp
  rw [capAlpha_one_eq_capOne] at hlub
  have hanti : ∀ R, Antitone fun k => familySup fun i => entGapRK (G i) p R k :=
    fun R k k' hk => familySup_le (familySup_nonneg fun i => entGapRK_nonneg hp0 hp) fun i =>
      (entGapRK_anti hp0 hp hk).trans (le_familySup (fun i => entGapRK_le_one hp0 hp) i)
  refine isLUB_limsup_of_bounds hlub (fun R k => ?_)
    (fun R k => familySup_nonneg fun i => gapSh_nonneg hp0 hp (hB1 k))
    (fun R k => familySup_le zero_le_one fun i => gapSh_le_one hp0 hp (hB1 k))
    (eventually_familySup_le (capOne_nonneg hp0.le (by linarith)) hbo
      fun R k hk a ha i => gapSh_le_merged hp0 hp (hD i) hk ha.le (hb0 k) (hBH k) (hB1 k))
  exact ((hanti R).le_of_tendsto (hl R) k).trans (familySup_le
    (familySup_nonneg fun i => gapSh_nonneg hp0 hp (hB1 k)) fun i =>
      (entGapRK_le_gapSh hp0 hp (hB1 k)).trans
        (le_familySup (fun i => gapSh_le_one hp0 hp (hB1 k)) i))

/-- **Theorem 1, column "Fair bits", memory and ambiguity.** With `⌊b_k⌋` shared fair bits per
step, `b_k ≥ 0` and `b_k = o(k)`: the limits of `M` and `D` are `C_1 θ(𝒢)`. -/
theorem theorem1_bits (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k) (hbo : b =o[atTop] fun k => (k : ℝ)) :
    (IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        memSh (G i) p (bitBudget (b k)) R k) atTop) (capOne p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        memSh (G i) p (bitBudget (b k)) R k) atTop) (capOne p * theta G)) ∧
    (IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        gapSh (G i) p (bitBudget (b k)) R k) atTop) (capOne p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        gapSh (G i) p (bitBudget (b k)) R k) atTop) (capOne p * theta G)) :=
  ⟨theorem1_memory hD hp0 hp hb0 (fun k _ _ hw hB => shannon_le_of_bitBudget' (hb0 k) hw hB)
      (fun _ => bitBudget_one) hbo,
    theorem1_ambiguity hD hp0 hp hb0 (fun k _ _ hw hB => shannon_le_of_bitBudget' (hb0 k) hw hB)
      (fun _ => bitBudget_one) hbo⟩

/-- **Theorem 1, column `H_β, 0 < β ≤ 1`, memory and ambiguity.** Under the entropy budget
`H_β(S) ≤ b_k` with `0 < β ≤ 1`, `b_k ≥ 0` and `b_k = o(k)`: the limits of `M` and `D` are
`C_1 θ(𝒢)`. -/
theorem theorem1_renyi (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hbo : b =o[atTop] fun k => (k : ℝ)) :
    (IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        memSh (G i) p (renyiBudget β (b k)) R k) atTop) (capOne p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        memSh (G i) p (renyiBudget β (b k)) R k) atTop) (capOne p * theta G)) ∧
    (IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        gapSh (G i) p (renyiBudget β (b k)) R k) atTop) (capOne p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        gapSh (G i) p (renyiBudget β (b k)) R k) atTop) (capOne p * theta G)) :=
  ⟨theorem1_memory hD hp0 hp hb0 (fun _ _ _ hw hB => shannon_le_of_renyiBudget hβ0 hβ1 hw hB)
      (fun k => renyiBudget_one (hb0 k)) hbo,
    theorem1_ambiguity hD hp0 hp hb0
      (fun _ _ _ hw hB => shannon_le_of_renyiBudget hβ0 hβ1 hw hB)
      (fun k => renyiBudget_one (hb0 k)) hbo⟩

end Limit

end Irrev.Share.Limit
