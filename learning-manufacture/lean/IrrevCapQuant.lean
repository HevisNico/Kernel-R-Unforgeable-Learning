import IrrevCapConstruct
import IrrevCapLimit
import IrrevCapPredBridge

/-!
# The quantities of Theorem 1 on one graph

Assembly of the formalization of Theorem 1 of `capacity.tex` (section "Four quantities on the
same graph"). For a graph `G`, a flip rate `p`, a range `R` and a width `k` ("Use suprema
throughout"):

* `asymRK`: `A_{R,k}(G)`, the largest `σ` of a system of model (1) with `Δ_k = 0`;
  `asymCoinRK`: the same over systems with coin records;
* `memRK`: `M_{R,k}(G)`, the largest `m₁` of a system of model (1) with coin records;
* `entGapRK`: `D_{R,k}(G)`, the largest gap in `h` between two systems of model (1) with identical
  panel data;
* `predRK α`: `P_{α,R,k}(G)`, the risk (3) (`predRisk` of the prediction part, a real number since
  it is at most `1`, `predRisk_le_one`);
* `codeRK`: `L_{R,k}(G)`, the largest `n⁻¹ log₂ |C|` of a nonempty code defined by checks of
  radius `R` with minimum distance greater than `k`; `parityCodeRK`: the same for parity checks.

For each quantity this file proves the facts used by the limit argument `IrrevCapLimit`:
bounds `0 ≤ F ≤ M` for every `k`, monotonicity in `k` ("All the quantities are nonincreasing in
`k`"), the finite upper bounds `F ≤ c (s_{a,k}(G) + B a)` of the section "Upper bounds from one
missing region" (from the upper-bound part), and that the systems and codes of the construction
belong to the classes (`le_asymRK` etc.).
-/

noncomputable section

open scoped ENNReal

namespace Irrev
namespace Cap

open Finset Filter Topology

/-! ## General bounds for systems of model (1) -/

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ} {p : ℝ}
  {P : Config V → Config V → ℝ} {π : Config V → ℝ}

theorem isFlipSystem_row (h : Upper.IsFlipSystem G R p P π) :
    (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1 := by
  obtain ⟨S, h0, h1, rfl, -⟩ := h
  exact ⟨(Upper.flipDyn S p h0 h1).kernel_nonneg, (Upper.flipDyn S p h0 h1).sum_kernel⟩

theorem kernel_le_one (hnn : ∀ x y, 0 ≤ P x y) (hsum : ∀ x, ∑ y, P x y = 1) (x y : Config V) :
    P x y ≤ 1 :=
  (hsum x) ▸ single_le_sum (fun y _ => hnn x y) (mem_univ y)

theorem jointLaw_nonneg (hπ : IsStationary P π) (hnn : ∀ x y, 0 ≤ P x y) (x y : Config V) :
    0 ≤ jointLaw P π x y :=
  mul_nonneg (hπ.isLaw.nonneg x) (hnn x y)

/-- `σ ≤ log₂ (1/p)` for every system of model (1). -/
theorem timeAsymmetry_le_logb (hp0 : 0 < p) (hp : p ≤ 1 / 2) (h : Upper.IsFlipSystem G R p P π) :
    timeAsymmetry P π ≤ Real.logb 2 (1 / p) := by
  obtain ⟨hnn, hsum⟩ := isFlipSystem_row h
  obtain ⟨T, rfl, hπ, hP, hη⟩ := h.spec hp0 hp
  have hL : 0 ≤ Real.logb 2 (1 / p) :=
    Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hp0]; linarith)
  rw [Positive.timeAsymmetry_eq hπ hP hsum]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact hL
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  have hb : ∀ x y, Real.logb 2 (T.kernel x y) - Real.logb 2 (T.kernel y x) ≤
      Real.logb 2 (1 / p) * Fintype.card V := by
    intro x y
    have h1 : Real.logb 2 (T.kernel x y) ≤ 0 :=
      Real.logb_nonpos one_lt_two (hP x y).le (kernel_le_one hnn hsum x y)
    have h2 : p ^ Fintype.card V ≤ T.kernel y x := Positive.pow_card_le_kernel hη hp0.le hsum y x
    have h3 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2
    rw [Real.logb_pow] at h3
    rw [one_div, Real.logb_inv]
    nlinarith
  calc ∑ x, ∑ y, jointLaw T.kernel π x y * (Real.logb 2 (T.kernel x y) -
        Real.logb 2 (T.kernel y x)) ≤
        ∑ x, ∑ y, jointLaw T.kernel π x y * (Real.logb 2 (1 / p) * Fintype.card V) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hb x y) (jointLaw_nonneg hπ hnn x y)
    _ = Real.logb 2 (1 / p) * Fintype.card V := by
        simp only [← sum_mul]
        rw [Upper.sum_jointLaw_eq_one hπ hsum, one_mul]

theorem condEntropy_nonneg (hπ : IsStationary P π) (hnn : ∀ x y, 0 ≤ P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) : 0 ≤ condEntropy P π := by
  unfold condEntropy
  rw [neg_nonneg]
  exact sum_nonpos fun x _ => sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos
    (jointLaw_nonneg hπ hnn x y)
    (Real.logb_nonpos one_lt_two (hnn x y) (kernel_le_one hnn hsum x y))

theorem condEntropy_le_card (hπ : IsStationary P π) (hnn : ∀ x y, 0 ≤ P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) : condEntropy P π ≤ Fintype.card V := by
  have hrow : ∀ x, -∑ y, P x y * Real.logb 2 (P x y) ≤ Fintype.card V := by
    intro x
    have h := Positive.sum_mul_logb_div_le (P x) (fun _ => 1) (hnn x) (hsum x) (fun _ => one_pos)
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      mul_one, one_div, Real.logb_inv] at h
    push_cast at h
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
    simpa [sum_neg_distrib] using h
  unfold condEntropy
  calc -∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (P x y) =
        ∑ x, π x * -∑ y, P x y * Real.logb 2 (P x y) := by
        simp only [jointLaw, mul_sum, mul_assoc, ← sum_neg_distrib, mul_neg]
    _ ≤ ∑ x, π x * Fintype.card V :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hπ.isLaw.nonneg x)
    _ = Fintype.card V := by rw [← sum_mul, hπ.isLaw.sum_eq_one, one_mul]

theorem entropyRate_mem (h : Upper.IsFlipSystem G R p P π) :
    0 ≤ entropyRate P π ∧ entropyRate P π ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := isFlipSystem_row h
  obtain ⟨_, _, _, _, hπ⟩ := h
  unfold entropyRate
  refine ⟨div_nonneg (condEntropy_nonneg hπ hnn hsum) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast hn)]
    exact condEntropy_le_card hπ hnn hsum

theorem memoryRate_le_one (hp0 : 0 < p) (hp : p ≤ 1 / 2) (h : Upper.IsFlipSystem G R p P π) :
    Upper.memoryRate P π ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := isFlipSystem_row h
  obtain ⟨T, rfl, hπ, hP, -⟩ := h.spec hp0 hp
  unfold Upper.memoryRate
  rw [Upper.mutualInfo_eq hπ hP]
  have h1 := Upper.outEntropy_le hπ
  have h2 := condEntropy_nonneg hπ hnn hsum
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast hn)]
    linarith

/-- Rényi entropies of laws are nonnegative. -/
theorem renyiEnt_nonneg {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ) {α : ℝ≥0∞}
    (hα : α ≠ 0) : 0 ≤ renyiEnt α μ := by
  have h := renyiEnt_pushLaw_le hμ (fun _ => ()) hα
  have hu : pushLaw (fun _ : Ω => ()) μ = unifLaw Unit := by
    funext u
    simp only [pushLaw, unifLaw, Fintype.card_unit, Nat.cast_one, inv_one]
    simpa using hμ.sum_eq_one
  rw [hu, renyiEnt_unifLaw hα, Fintype.card_unit, Nat.cast_one, Real.logb_one] at h
  exact h

/-- The risk (3) is at most `1` (the uniform predictor). -/
theorem predRisk_le_one [Nonempty V] {α : ℝ≥0∞} (hα : α ≠ 0) (k : ℕ) :
    predRisk α (Upper.IsFlipSystem G R p) k ≤ 1 := by
  have h := predRisk_le_unif hα (C := Upper.IsFlipSystem G R p) (k := k) (h₀ := 0)
    fun P π hP x => by
      obtain ⟨hnn, hsum⟩ := isFlipSystem_row hP
      exact ⟨⟨hnn x, hsum x⟩, renyiEnt_nonneg ⟨hnn x, hsum x⟩ hα⟩
  rw [sub_zero, ENNReal.ofReal_natCast] at h
  refine h.trans (le_of_eq ?_)
  exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-! ### Fair coins -/

theorem timeAsymmetry_coin : timeAsymmetry (Upper.coinKernel (V := V)) uniformLaw = 0 := by
  unfold timeAsymmetry
  have : ∀ x y : Config V, jointLaw Upper.coinKernel uniformLaw x y /
      jointLaw Upper.coinKernel uniformLaw y x = 1 := fun x y => by
    unfold jointLaw Upper.coinKernel uniformLaw
    exact div_self (by positivity)
  simp [this]

theorem memoryRate_coin : Upper.memoryRate (Upper.coinKernel (V := V)) uniformLaw = 0 := by
  unfold Upper.memoryRate Upper.mutualInfo
  have : ∀ x y : Config V, jointLaw Upper.coinKernel uniformLaw x y /
      (uniformLaw x * Upper.outLaw Upper.coinKernel uniformLaw y) = 1 := fun x y => by
    rw [Upper.outLaw_eq Upper.isStationary_coin]
    unfold jointLaw Upper.coinKernel uniformLaw
    exact div_self (by positivity)
  simp [this]

theorem entropyRate_coin [Nonempty V] :
    entropyRate (Upper.coinKernel (V := V)) uniformLaw = 1 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hsum : ∀ x : Config V, ∑ y, Upper.coinKernel x y = 1 := fun x => by
    unfold Upper.coinKernel
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hJ := Upper.sum_jointLaw_eq_one Upper.isStationary_coin hsum
  unfold entropyRate condEntropy
  have : ∀ x y : Config V, Real.logb 2 (Upper.coinKernel x y) = -Fintype.card V := fun x y => by
    unfold Upper.coinKernel
    rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  simp only [this, mul_neg, sum_neg_distrib, neg_neg, ← sum_mul, hJ, one_mul]
  exact div_self hn.ne'

/-! ### Monotonicity in the width -/

theorem obsError_mono {k k' : ℕ} (hk : k ≤ k') (P : Config V → Config V → ℝ)
    (π : Config V → ℝ) : Upper.obsError k P π ≤ Upper.obsError k' P π := by
  unfold Upper.obsError
  exact sup'_mono _ (fun B hB => by simp only [mem_filter] at hB ⊢; exact ⟨hB.1, hB.2.trans hk⟩)
    _

theorem CoinRecords.mono {k k' : ℕ} (hk : k ≤ k') (h : CoinRecords k' P π) :
    CoinRecords k P π :=
  fun t S hS a => h t S (fun i => (hS i).trans hk) a

omit [DecidableEq V] in
theorem minDistGT_mono {k k' : ℕ} (hk : k ≤ k') {C : Finset (Config V)}
    (h : Upper.MinDistGT k' C) : Upper.MinDistGT k C :=
  fun x hx y hy hxy => lt_of_le_of_lt hk (h x hx y hy hxy)

/-- The two forms of `s_{a,k}(G)` in the geometry and the upper-bound parts agree. -/
theorem sFrac_eq_sAK [DecidableRel G.Adj] (a : ℝ) (k : ℕ) : Upper.sFrac G a k = sAK G a k := by
  unfold Upper.sFrac sAK maxCore
  congr 2

/-- The singleton `{0}` is defined by the parity checks `x_v = 0`. -/
theorem isParityCode_singleton : IsParityCode G R {fun _ => false} := by
  refine ⟨Set.range fun v : V => (v, Pi.single v 1), ?_, fun x => ?_⟩
  · rintro _ ⟨v, rfl⟩ w hw
    by_cases h : w = v
    · rw [h]; exact mem_ball_self G R v
    · exact absurd (by simp [h]) hw
  · simp only [mem_singleton, Set.forall_mem_range]
    have : ∀ v, ∑ w, (Pi.single v (1 : ZMod 2) : V → ZMod 2) w * Network.bz (x w) =
        Network.bz (x v) := by
      intro v
      rw [Fintype.sum_eq_single v (fun w hw => by simp [hw])]
      simp
    simp only [this]
    constructor
    · rintro rfl v; rfl
    · intro h
      funext v
      have := h v
      revert this
      cases x v <;> decide

end General

/-! ## The quantities -/

section Quantities

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : ℝ) (R k : ℕ)

/-- `A_{R,k}(G)`: the largest `σ` of a system of model (1) with `Δ_k = 0`. -/
def asymRK : ℝ :=
  sSup {σ | ∃ P π, Upper.IsFlipSystem G R p P π ∧ Upper.obsError k P π = 0 ∧
    timeAsymmetry P π = σ}

/-- The largest `σ` of a system of model (1) with coin records at budget `k`. -/
def asymCoinRK : ℝ :=
  sSup {σ | ∃ P π, Upper.IsFlipSystem G R p P π ∧ CoinRecords k P π ∧ timeAsymmetry P π = σ}

/-- `M_{R,k}(G)`: the largest `m₁` of a system of model (1) with coin records at budget `k`. -/
def memRK : ℝ :=
  sSup {m₁ | ∃ P π, Upper.IsFlipSystem G R p P π ∧ CoinRecords k P π ∧
    Upper.memoryRate P π = m₁}

/-- `D_{R,k}(G)`: the largest gap in `h` between two systems of model (1) with identical panel
data at budget `k`. -/
def entGapRK : ℝ :=
  sSup {d | ∃ P₁ π₁ P₂ π₂, Upper.IsFlipSystem G R p P₁ π₁ ∧ Upper.IsFlipSystem G R p P₂ π₂ ∧
    localData k P₁ π₁ = localData k P₂ π₂ ∧ |entropyRate P₁ π₁ - entropyRate P₂ π₂| = d}

/-- `P_{α,R,k}(G)`: the minimax risk (3) of the class of systems of model (1), as a real number
(it is at most `1`, `predRisk_le_one`). -/
def predRK (α : ℝ≥0∞) : ℝ := (predRisk α (Upper.IsFlipSystem G R p) k).toReal

/-- `L_{R,k}(G)`: the largest `n⁻¹ log₂ |C|` of a nonempty code defined by checks of radius `R`
with minimum distance greater than `k`. -/
def codeRK : ℝ :=
  sSup {r | ∃ C : Finset (Config V), C.Nonempty ∧ Upper.IsCheckCode G R C ∧
    Upper.MinDistGT k C ∧ Real.logb 2 #C / Fintype.card V = r}

/-- The same for codes defined by parity checks of radius `R`. -/
def parityCodeRK : ℝ :=
  sSup {r | ∃ C : Finset (Config V), C.Nonempty ∧ IsParityCode G R C ∧
    Upper.MinDistGT k C ∧ Real.logb 2 #C / Fintype.card V = r}

variable {G p R k}

/-! ### Time asymmetry -/

section Asym

variable (hp0 : 0 < p) (hp : p < 1 / 2)
include hp0 hp

theorem bddAbove_asym : BddAbove {σ | ∃ P π, Upper.IsFlipSystem G R p P π ∧
    Upper.obsError k P π = 0 ∧ timeAsymmetry P π = σ} :=
  ⟨Real.logb 2 (1 / p), by rintro _ ⟨P, π, h, -, rfl⟩; exact timeAsymmetry_le_logb hp0 hp.le h⟩

theorem coin_mem_asym : (0 : ℝ) ∈ {σ | ∃ P π, Upper.IsFlipSystem G R p P π ∧
    Upper.obsError k P π = 0 ∧ timeAsymmetry P π = σ} :=
  ⟨_, _, Upper.isFlipSystem_coin G R hp0.le (by linarith),
    (coinRecords_coin k).obsError_eq_zero, timeAsymmetry_coin⟩

theorem le_asymRK {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : Upper.IsFlipSystem G R p P π) (h0 : Upper.obsError k P π = 0) :
    timeAsymmetry P π ≤ asymRK G p R k :=
  le_csSup (bddAbove_asym hp0 hp) ⟨P, π, h, h0, rfl⟩

theorem asymRK_nonneg : 0 ≤ asymRK G p R k :=
  le_csSup (bddAbove_asym hp0 hp) (coin_mem_asym hp0 hp)

theorem asymRK_le_logb : asymRK G p R k ≤ Real.logb 2 (1 / p) :=
  csSup_le ⟨0, coin_mem_asym hp0 hp⟩ fun _ ⟨_, _, h, _, hσ⟩ =>
    hσ ▸ timeAsymmetry_le_logb hp0 hp.le h

theorem asymRK_anti : Antitone fun k => asymRK G p R k := fun k₁ _ hk =>
  csSup_le_csSup (bddAbove_asym hp0 hp) ⟨0, coin_mem_asym hp0 hp⟩
    fun _ ⟨P, π, h, h0, hσ⟩ => ⟨P, π, h, le_antisymm (h0 ▸ obsError_mono hk P π)
      (Upper.obsError_nonneg k₁ P π), hσ⟩

/-- **Upper bound for `A`** (Proposition 3 with `Δ_k = 0`):
`A_{R,k}(G) ≤ Γ (s_{a,k}(G) + B a)` with `B = 2 v_R / (1/2 - p)`, for `k ≥ v_R = (D+1)^R`. -/
theorem asymRK_le_upper [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D)
    (hk : (D + 1) ^ R ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    asymRK G p R k ≤
      Upper.asymConst p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R / (1 / 2 - p) * a) := by
  refine csSup_le ⟨0, coin_mem_asym hp0 hp⟩ fun _ ⟨P, π, h, h0, hσ⟩ => ?_
  rw [← hσ]
  have h3 := Upper.prop3 hD hk ha hp0 hp.le h
  rw [h0, zero_add, sFrac_eq_sAK] at h3
  refine h3.trans (le_of_eq ?_)
  have hne : (1 / 2 - p) ≠ 0 := by linarith
  have e : Upper.asymConst p * (2 * ((D : ℝ) + 1) ^ R / (1 / 2 - p) * a) =
      Upper.logOdds p * (2 * ((D : ℝ) + 1) ^ R * a) := by
    have hne' : (1 - 2 * p) ≠ 0 := by linarith
    unfold Upper.asymConst
    field_simp
  rw [mul_add, e]

end Asym

section AsymCoin

variable (hp0 : 0 < p) (hp : p < 1 / 2)
include hp0 hp

theorem bddAbove_asymCoin : BddAbove {σ | ∃ P π, Upper.IsFlipSystem G R p P π ∧
    CoinRecords k P π ∧ timeAsymmetry P π = σ} :=
  ⟨Real.logb 2 (1 / p), by rintro _ ⟨P, π, h, -, rfl⟩; exact timeAsymmetry_le_logb hp0 hp.le h⟩

theorem coin_mem_asymCoin : (0 : ℝ) ∈ {σ | ∃ P π, Upper.IsFlipSystem G R p P π ∧
    CoinRecords k P π ∧ timeAsymmetry P π = σ} :=
  ⟨_, _, Upper.isFlipSystem_coin G R hp0.le (by linarith), coinRecords_coin k,
    timeAsymmetry_coin⟩

theorem le_asymCoinRK {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : Upper.IsFlipSystem G R p P π) (hc : CoinRecords k P π) :
    timeAsymmetry P π ≤ asymCoinRK G p R k :=
  le_csSup (bddAbove_asymCoin hp0 hp) ⟨P, π, h, hc, rfl⟩

theorem asymCoinRK_nonneg : 0 ≤ asymCoinRK G p R k :=
  le_csSup (bddAbove_asymCoin hp0 hp) (coin_mem_asymCoin hp0 hp)

theorem asymCoinRK_le_logb : asymCoinRK G p R k ≤ Real.logb 2 (1 / p) :=
  csSup_le ⟨0, coin_mem_asymCoin hp0 hp⟩ fun _ ⟨_, _, h, _, hσ⟩ =>
    hσ ▸ timeAsymmetry_le_logb hp0 hp.le h

theorem asymCoinRK_anti : Antitone fun k => asymCoinRK G p R k := fun _ _ hk =>
  csSup_le_csSup (bddAbove_asymCoin hp0 hp) ⟨0, coin_mem_asymCoin hp0 hp⟩
    fun _ ⟨P, π, h, hc, hσ⟩ => ⟨P, π, h, hc.mono hk, hσ⟩

/-- Coin records imply `Δ_k = 0`, so `σ` is bounded as for `A`. -/
theorem asymCoinRK_le_asymRK : asymCoinRK G p R k ≤ asymRK G p R k :=
  csSup_le ⟨0, coin_mem_asymCoin hp0 hp⟩ fun _ ⟨_, _, h, hc, hσ⟩ =>
    hσ ▸ le_asymRK hp0 hp h hc.obsError_eq_zero

end AsymCoin

/-! ### Memory -/

section Mem

variable (hp0 : 0 < p) (hp : p < 1 / 2)
include hp0 hp

theorem bddAbove_mem : BddAbove {m₁ | ∃ P π, Upper.IsFlipSystem G R p P π ∧
    CoinRecords k P π ∧ Upper.memoryRate P π = m₁} :=
  ⟨1, by rintro _ ⟨P, π, h, -, rfl⟩; exact memoryRate_le_one hp0 hp.le h⟩

theorem coin_mem_mem : (0 : ℝ) ∈ {m₁ | ∃ P π, Upper.IsFlipSystem G R p P π ∧
    CoinRecords k P π ∧ Upper.memoryRate P π = m₁} :=
  ⟨_, _, Upper.isFlipSystem_coin G R hp0.le (by linarith), coinRecords_coin k, memoryRate_coin⟩

theorem le_memRK {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : Upper.IsFlipSystem G R p P π) (hc : CoinRecords k P π) :
    Upper.memoryRate P π ≤ memRK G p R k :=
  le_csSup (bddAbove_mem hp0 hp) ⟨P, π, h, hc, rfl⟩

theorem memRK_nonneg : 0 ≤ memRK G p R k :=
  le_csSup (bddAbove_mem hp0 hp) (coin_mem_mem hp0 hp)

theorem memRK_le_one : memRK G p R k ≤ 1 :=
  csSup_le ⟨0, coin_mem_mem hp0 hp⟩ fun _ ⟨_, _, h, _, hm⟩ => hm ▸ memoryRate_le_one hp0 hp.le h

theorem memRK_anti : Antitone fun k => memRK G p R k := fun _ _ hk =>
  csSup_le_csSup (bddAbove_mem hp0 hp) ⟨0, coin_mem_mem hp0 hp⟩
    fun _ ⟨P, π, h, hc, hm⟩ => ⟨P, π, h, hc.mono hk, hm⟩

/-- **Upper bound for `M`**: `M_{R,k}(G) ≤ C₁ (s_{a,k}(G) + 2 v_R a)` for `k ≥ 1`. -/
theorem memRK_le_upper [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) (hk : 1 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) :
    memRK G p R k ≤ capAlpha 1 p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) := by
  refine csSup_le ⟨0, coin_mem_mem hp0 hp⟩ fun _ ⟨P, π, h, hc, hm⟩ => ?_
  rw [← hm]
  have h1 := Upper.memoryRate_le hD hk ha hp0 hp.le h hc.localData_eq
  rw [sFrac_eq_sAK] at h1
  refine h1.trans (le_of_eq ?_)
  rw [capAlpha_one, Upper.capOne, Upper.binEntBits_eq]
  ring

end Mem

/-! ### Entropy-rate ambiguity -/

section EntGap

variable (hp0 : 0 < p) (hp : p < 1 / 2)
include hp0 hp

omit hp0 hp in
theorem entGap_le_one : ∀ d ∈ {d | ∃ P₁ π₁ P₂ π₂, Upper.IsFlipSystem G R p P₁ π₁ ∧
    Upper.IsFlipSystem G R p P₂ π₂ ∧ localData k P₁ π₁ = localData k P₂ π₂ ∧
    |entropyRate P₁ π₁ - entropyRate P₂ π₂| = d}, d ≤ 1 := by
  rintro _ ⟨P₁, π₁, P₂, π₂, h₁, h₂, -, rfl⟩
  have e₁ := entropyRate_mem h₁
  have e₂ := entropyRate_mem h₂
  rw [abs_le]
  constructor <;> linarith

omit hp0 hp in
theorem bddAbove_entGap : BddAbove {d | ∃ P₁ π₁ P₂ π₂, Upper.IsFlipSystem G R p P₁ π₁ ∧
    Upper.IsFlipSystem G R p P₂ π₂ ∧ localData k P₁ π₁ = localData k P₂ π₂ ∧
    |entropyRate P₁ π₁ - entropyRate P₂ π₂| = d} :=
  ⟨1, entGap_le_one⟩

theorem coin_mem_entGap : (0 : ℝ) ∈ {d | ∃ P₁ π₁ P₂ π₂, Upper.IsFlipSystem G R p P₁ π₁ ∧
    Upper.IsFlipSystem G R p P₂ π₂ ∧ localData k P₁ π₁ = localData k P₂ π₂ ∧
    |entropyRate P₁ π₁ - entropyRate P₂ π₂| = d} :=
  ⟨_, _, _, _, Upper.isFlipSystem_coin G R hp0.le (by linarith),
    Upper.isFlipSystem_coin G R hp0.le (by linarith), rfl, by simp⟩

omit hp0 hp in
theorem le_entGapRK {P₁ P₂ : Config V → Config V → ℝ} {π₁ π₂ : Config V → ℝ}
    (h₁ : Upper.IsFlipSystem G R p P₁ π₁) (h₂ : Upper.IsFlipSystem G R p P₂ π₂)
    (heq : localData k P₁ π₁ = localData k P₂ π₂) :
    |entropyRate P₁ π₁ - entropyRate P₂ π₂| ≤ entGapRK G p R k :=
  le_csSup bddAbove_entGap ⟨P₁, π₁, P₂, π₂, h₁, h₂, heq, rfl⟩

theorem entGapRK_nonneg : 0 ≤ entGapRK G p R k :=
  le_csSup bddAbove_entGap (coin_mem_entGap hp0 hp)

theorem entGapRK_le_one : entGapRK G p R k ≤ 1 :=
  csSup_le ⟨0, coin_mem_entGap hp0 hp⟩ entGap_le_one

theorem entGapRK_anti : Antitone fun k => entGapRK G p R k := fun _ _ hk =>
  csSup_le_csSup bddAbove_entGap ⟨0, coin_mem_entGap hp0 hp⟩
    fun _ ⟨P₁, π₁, P₂, π₂, h₁, h₂, heq, hd⟩ =>
      ⟨P₁, π₁, P₂, π₂, h₁, h₂, Network.localData_mono hk heq, hd⟩

/-- **Upper bound for `D`**: `D_{R,k}(G) ≤ C₁ (s_{a,k}(G) + 2 v_R a)` for `k ≥ 1`. -/
theorem entGapRK_le_upper [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) (hk : 1 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) :
    entGapRK G p R k ≤ capAlpha 1 p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) := by
  refine csSup_le ⟨0, coin_mem_entGap hp0 hp⟩ fun _ ⟨P₁, π₁, P₂, π₂, h₁, h₂, heq, hd⟩ => ?_
  rw [← hd]
  have h1 := Upper.entropyRate_gap_le hD hk ha hp0 hp.le h₁ h₂ heq
  rw [sFrac_eq_sAK] at h1
  refine h1.trans (le_of_eq ?_)
  rw [capAlpha_one, Upper.capOne, Upper.binEntBits_eq]
  ring

end EntGap

/-! ### Prediction -/

section Pred

variable [Nonempty V] {α : ℝ≥0∞} (hα : α ≠ 0) (hp0 : 0 < p) (hp : p < 1 / 2)

omit [Nonempty V] in
theorem predRK_nonneg : 0 ≤ predRK G p R k α := ENNReal.toReal_nonneg

include hα in
theorem predRK_le_one : predRK G p R k α ≤ 1 := by
  have h := predRisk_le_one (G := G) (R := R) (p := p) hα k
  unfold predRK
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

include hα in
theorem predRK_anti : Antitone fun k => predRK G p R k α := fun _ _ hk =>
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (predRisk_le_one hα _))
    (predRisk_antitone hk)

include hα in
theorem le_predRK {x : ℝ} (h : ENNReal.ofReal x ≤ predRisk α (Upper.IsFlipSystem G R p) k) :
    x ≤ predRK G p R k α :=
  (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (predRisk_le_one hα _))).1 h

include hα hp0 hp in
/-- **Upper bound for `P_α`**: one predictor from the panel data gives
`P_{α,R,k}(G) ≤ C_α (s_{a,k}(G) + 2 v_R a)` for `k ≥ 1` and every order `0 < α ≤ ∞`. -/
theorem predRK_le_upper [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) (hk : 1 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) :
    predRK G p R k α ≤ capAlpha α p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) := by
  obtain ⟨pred, hpred⟩ := Upper.prediction_upper (R := R) hD hk ha hp0 hp.le
  set X := Upper.sFrac G a k + 2 * ((D : ℝ) + 1) ^ R * a with hX
  have hXnn : 0 ≤ X := add_nonneg (Upper.sFrac_nonneg a k) (by positivity)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hcα := capAlpha_nonneg hp0.le (by linarith : p ≤ 1) hα
  -- the divergence of the predictor at every input
  have hdiv : ∀ P π, Upper.IsFlipSystem G R p P π → ∀ x,
      IsLaw (pred (localData k P π) x) ∧
      renyiDiv α (P x) (pred (localData k P π) x) ≤
        ENNReal.ofReal (capAlpha α p * X * Fintype.card V) := by
    intro P π hP x
    obtain ⟨hpos, hnorm, hkl, hmax, hren⟩ := hpred P π hP
    obtain ⟨hnn, hsum⟩ := isFlipSystem_row hP
    have hlaw : IsLaw (P x) := ⟨hnn x, hsum x⟩
    refine ⟨⟨fun y => (hpos x y).le, hnorm x⟩, ?_⟩
    rcases order_cases hα with rfl | rfl | ⟨b, hb0, hb1, rfl⟩ | ⟨b, hb1, rfl⟩
    · refine renyiDiv_top_le hlaw (hpos x) fun y => ?_
      have h := (Upper.maxDiv_le_iff.1 ((div_le_iff₀ hn).1 (hmax x))) y
      rw [capAlpha_top (by linarith)]
      unfold Upper.capInf at h
      linarith
    · rw [renyiDiv_one_eq_klDiv hlaw (hpos x)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := (div_le_iff₀ hn).1 (hkl x)
      rw [capAlpha_one]
      unfold Upper.capOne at h
      rw [Upper.binEntBits_eq] at h
      linarith
    · rw [renyiDiv_ofReal_eq hlaw (hpos x) hb0 hb1.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := (div_le_iff₀ hn).1 (hren b hb0 hb1.ne x)
      rw [capAlpha_ofReal_eq hb0 hb1.ne]
      unfold Upper.capRenyi Upper.renyiEntBit Upper.renyiDiv at h
      linarith
    · rw [renyiDiv_ofReal_eq hlaw (hpos x) (by linarith) hb1.ne']
      refine ENNReal.ofReal_le_ofReal ?_
      have h := (div_le_iff₀ hn).1 (hren b (by linarith) hb1.ne' x)
      rw [capAlpha_ofReal_eq (by linarith) hb1.ne']
      unfold Upper.capRenyi Upper.renyiEntBit Upper.renyiDiv at h
      linarith
  have h := predRisk_le_of_predictor (k := k) (α := α) (C := Upper.IsFlipSystem G R p) pred hdiv
  have h' : ENNReal.ofReal (capAlpha α p * X * Fintype.card V) / Fintype.card V =
      ENNReal.ofReal (capAlpha α p * X) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hcα hXnn), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  rw [h'] at h
  unfold predRK
  rw [← sFrac_eq_sAK]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hcα hXnn) h

end Pred

/-! ### Codes -/

section Code

variable [Nonempty V]

theorem logb_card_div_le_one (C : Finset (Config V)) :
    Real.logb 2 #C / Fintype.card V ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rcases C.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero, Real.logb_zero, zero_div]; exact zero_le_one
  rw [div_le_one hn]
  have h1 : (#C : ℝ) ≤ 2 ^ Fintype.card V := by
    have := card_le_univ C
    rw [Fintype.card_fun, Fintype.card_bool] at this
    exact_mod_cast this
  calc Real.logb 2 #C ≤ Real.logb 2 (2 ^ Fintype.card V) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hne.card_pos) h1
    _ = Fintype.card V := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

theorem bddAbove_code : BddAbove {r | ∃ C : Finset (Config V), C.Nonempty ∧
    Upper.IsCheckCode G R C ∧ Upper.MinDistGT k C ∧ Real.logb 2 #C / Fintype.card V = r} :=
  ⟨1, by rintro _ ⟨C, -, -, -, rfl⟩; exact logb_card_div_le_one C⟩

omit [DecidableEq V] [Nonempty V] in
theorem singleton_mem_code : (0 : ℝ) ∈ {r | ∃ C : Finset (Config V), C.Nonempty ∧
    Upper.IsCheckCode G R C ∧ Upper.MinDistGT k C ∧ Real.logb 2 #C / Fintype.card V = r} :=
  ⟨{fun _ => false}, singleton_nonempty _, Upper.isCheckCode_singleton,
    Upper.minDistGT_singleton k _, by simp⟩

theorem le_codeRK {C : Finset (Config V)} (hne : C.Nonempty) (hC : Upper.IsCheckCode G R C)
    (hd : Upper.MinDistGT k C) : Real.logb 2 #C / Fintype.card V ≤ codeRK G R k :=
  le_csSup bddAbove_code ⟨C, hne, hC, hd, rfl⟩

theorem codeRK_nonneg : 0 ≤ codeRK G R k := le_csSup bddAbove_code singleton_mem_code

theorem codeRK_le_one : codeRK G R k ≤ 1 :=
  csSup_le ⟨0, singleton_mem_code⟩ fun _ ⟨C, _, _, _, hr⟩ => hr ▸ logb_card_div_le_one C

theorem codeRK_anti : Antitone fun k => codeRK G R k := fun _ _ hk =>
  csSup_le_csSup bddAbove_code ⟨0, singleton_mem_code⟩
    fun _ ⟨C, hne, hC, hd, hr⟩ => ⟨C, hne, hC, minDistGT_mono hk hd, hr⟩

omit [Nonempty V] in
/-- **Upper bound for `L`**: `L_{R,k}(G) ≤ s_{a,k}(G) + 2 v_R a` for `k ≥ 1`. -/
theorem codeRK_le_upper [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) (hk : 1 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) :
    codeRK G R k ≤ 1 * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) := by
  refine csSup_le ⟨0, singleton_mem_code⟩ fun _ ⟨C, _, hC, hd, hr⟩ => ?_
  rw [← hr, one_mul, ← sFrac_eq_sAK]
  exact Upper.code_rate_le hD hk ha hC hd

theorem bddAbove_parityCode : BddAbove {r | ∃ C : Finset (Config V), C.Nonempty ∧
    IsParityCode G R C ∧ Upper.MinDistGT k C ∧ Real.logb 2 #C / Fintype.card V = r} :=
  ⟨1, by rintro _ ⟨C, -, -, -, rfl⟩; exact logb_card_div_le_one C⟩

omit [Nonempty V] in
theorem singleton_mem_parityCode : (0 : ℝ) ∈ {r | ∃ C : Finset (Config V), C.Nonempty ∧
    IsParityCode G R C ∧ Upper.MinDistGT k C ∧ Real.logb 2 #C / Fintype.card V = r} :=
  ⟨{fun _ => false}, singleton_nonempty _, isParityCode_singleton,
    Upper.minDistGT_singleton k _, by simp⟩

theorem le_parityCodeRK {C : Finset (Config V)} (hne : C.Nonempty) (hC : IsParityCode G R C)
    (hd : Upper.MinDistGT k C) : Real.logb 2 #C / Fintype.card V ≤ parityCodeRK G R k :=
  le_csSup bddAbove_parityCode ⟨C, hne, hC, hd, rfl⟩

theorem parityCodeRK_nonneg : 0 ≤ parityCodeRK G R k :=
  le_csSup bddAbove_parityCode singleton_mem_parityCode

theorem parityCodeRK_le_one : parityCodeRK G R k ≤ 1 :=
  csSup_le ⟨0, singleton_mem_parityCode⟩ fun _ ⟨C, _, _, _, hr⟩ => hr ▸ logb_card_div_le_one C

theorem parityCodeRK_anti : Antitone fun k => parityCodeRK G R k := fun _ _ hk =>
  csSup_le_csSup bddAbove_parityCode ⟨0, singleton_mem_parityCode⟩
    fun _ ⟨C, hne, hC, hd, hr⟩ => ⟨C, hne, hC, minDistGT_mono hk hd, hr⟩

/-- Parity checks are checks, so `parityCodeRK ≤ codeRK`. -/
theorem parityCodeRK_le_codeRK : parityCodeRK G R k ≤ codeRK G R k :=
  csSup_le ⟨0, singleton_mem_parityCode⟩ fun _ ⟨_, hne, hC, hd, hr⟩ =>
    hr ▸ le_codeRK hne hC.isCheckCode hd

end Code

end Quantities

end Cap
end Irrev
