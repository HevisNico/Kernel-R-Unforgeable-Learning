import IrrevShareThm10Bounds
import IrrevShareThm10Edgeless
import IrrevShareMask
import IrrevShareEdgeMain
import IrrevCapLimit

/-!
# The limits of Theorem 10: budgets, the order of limits and the regime of the constructions

"When does shared randomness change what a graph can hide?", convention (limits) and the proof of
Theorem 10:

> `F = sup_{R < ∞} limsup_{k → ∞} sup_{G ∈ 𝒢} F_{R,k}(G)`. [...] Budgets may oscillate.
>
> Consider a sequence with `limsup_k b_k/k = ∞` in any column of Theorem 1.
>
> Fix `0 < ε < 1/2`. Let `m = ck`, `n = 2m`, `d = Lk` with `c` large and
> `L = ⌈log(2ec)⌉ + 2`. We can arrange `d/n` as small as desired. Along infinitely many `k` the
> budget supplies `d` fair bits under any of the stated prices. [...] For each fixed `ε` and
> sufficiently large fixed `c`, let `k` grow along the feasible subsequence. Now take `c`
> arbitrarily large and then `ε` arbitrarily small.

A budget is given for every width `k` as a signal budget `B_k`. The only property of the budgets
the constructions use is `AllowsBits B_k (Lk)` along infinitely many `k` for every fixed `L`:
the image of `Lk` fair bits is allowed. For the bit budget `b_k` (`bitBudget`) and for the
entropy budgets `H_β(S) ≤ b_k` (`renyiBudget`, every order `0 < β ≤ ∞`) this follows from
`limsup_k b_k / k = ∞`, stated as `UnboundedRate b`: for every `L`, `b_k ≥ L k` for infinitely
many `k`.

The value of (limits) is stated with `IsLUB` over the radii, of the `limsup` in `k` of the worst
case over the family (`familySup`). `isLUB_limsup` reduces it to four facts: the quantities are
nonnegative and bounded, eventually at most the target at every radius, and, at one radius,
frequently within any `δ > 0` of the target. The construction parameters enter only through the
loss `errAt ℓ (L/c) = (L/c)/2 + ℓ √((L/c) ln 2 / 4)`, which tends to `0` as `c → ∞`
(`tendsto_errAt`), since `L/c → 0` (`tendsto_widthRatio_div`).

## Definitions
* `AllowsBits B d`: the budget `B` allows the image of `d` fair bits.
* `UnboundedRate b`: `limsup_k b_k / k = ∞`.
* `errAt ℓ x`: the loss `x/2 + ℓ √(x ln 2 / 4)` of the constructions at `x = L/c`.

## Main results
* `allowsBits_bitBudget`, `allowsBits_renyiBudget`: `UnboundedRate b` supplies `Lk` fair bits
  infinitely often under the bit budget and under every entropy budget.
* `limsup_eq_of_bounds`, `isLUB_limsup`: the abstract limit argument.
* `tendsto_widthRatio_div`, `tendsto_errAt`, `exists_regime`: `c` large makes the loss small.
* `frequently_shift`, `frequently_halfReset`: along infinitely many `k`, a graph of the family
  attains the target up to `δ` (shift rule on any family containing all sizes, half reset on
  edgeless graphs; one edge per pair on paths is `frequently_path` in `IrrevShareThm10Main`).
* `theorem10_common`: on every family containing a graph of each size (paths and edgeless graphs
  in particular), under any budgets supplying `Lk` fair bits infinitely often,
  `M = C₁`, `D = C₁` and `P_α = C_α` in the sense of (limits), and the `limsup` is the same at
  every radius.
* `theorem10_edgeless_asym`: on every family of edgeless graphs containing a graph of each size,
  `A = Γ/2` with `Δ_k = 0` and with coin records.
-/

noncomputable section

open Finset Filter Topology
open scoped ENNReal

namespace Irrev.Share.Thm10

open Irrev Irrev.Cap Irrev.Network Irrev.Share.Mask

/-! ## Budgets supplying many fair bits -/

section Budgets

/-- The budget `B` allows the image of `d` independent fair bits. -/
def AllowsBits (B : SignalBudget) (d : ℕ) : Prop :=
  ∀ N (w : Fin N → ℝ), IsLaw w → bitBudget d N w → B N w

/-- `limsup_k b_k / k = ∞`: for every `L`, `b_k ≥ L k` for infinitely many `k`. -/
def UnboundedRate (b : ℕ → ℝ) : Prop := ∀ L : ℝ, ∃ᶠ k in atTop, L * k ≤ b k

/-- Budgets growing like `k²` have `limsup_k b_k / k = ∞`. -/
theorem unboundedRate_sq : UnboundedRate fun k => (k : ℝ) ^ 2 := by
  intro L
  refine (eventually_ge_atTop ⌈L⌉₊).frequently.mono fun k hk => ?_
  have h1 : L ≤ k := (Nat.le_ceil L).trans (by exact_mod_cast hk)
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **The bit budget.** With `limsup_k b_k / k = ∞`, the bit budget `b_k` supplies `Lk` fair
bits for infinitely many `k`. -/
theorem allowsBits_bitBudget {b : ℕ → ℝ} (hb : UnboundedRate b) (L : ℕ) :
    ∃ᶠ k in atTop, AllowsBits (bitBudget (b k)) (L * k) :=
  (hb L).mono fun _ hk _ _ _ hw => bitBudget_natCast_mono (by push_cast; exact hk) hw

/-- **The entropy budgets.** With `limsup_k b_k / k = ∞`, the entropy budget `H_β(S) ≤ b_k`
supplies `Lk` fair bits for infinitely many `k`, at every order `0 < β ≤ ∞`. -/
theorem allowsBits_renyiBudget {b : ℕ → ℝ} (hb : UnboundedRate b) {β : ℝ≥0∞} (hβ : β ≠ 0)
    (L : ℕ) : ∃ᶠ k in atTop, AllowsBits (renyiBudget β (b k)) (L * k) :=
  (hb L).mono fun _ hk _ _ hw hbw =>
    renyiBudget_of_bitBudget (by push_cast; exact hk) hβ hw hbw

end Budgets

/-! ## The abstract limit -/

section Abstract

/-- A bounded nonnegative sequence that is eventually at most `c` and frequently within any
`δ > 0` of `c` has `limsup = c`. -/
theorem limsup_eq_of_bounds {g : ℕ → ℝ} {c M : ℝ} (h0 : ∀ k, 0 ≤ g k) (hM : ∀ k, g k ≤ M)
    (hup : ∀ᶠ k in atTop, g k ≤ c) (hlow : ∀ δ : ℝ, 0 < δ → ∃ᶠ k in atTop, c - δ ≤ g k) :
    limsup g atTop = c := by
  refine le_antisymm (limsup_le_of_le (isCoboundedUnder_le_of_le atTop h0) hup) ?_
  exact le_of_forall_sub_le fun δ hδ =>
    le_limsup_of_frequently_le (hlow δ hδ) (isBoundedUnder_of ⟨M, hM⟩)

/-- **Convention (limits).** If `0 ≤ g_{R,k} ≤ M`, `g_{R,k} ≤ c` eventually in `k` for every
radius `R`, and at one radius `R₀` the values come within any `δ > 0` of `c` for infinitely many
`k`, then `c` is the least upper bound over `R` of `limsup_k g_{R,k}`. -/
theorem isLUB_limsup {g : ℕ → ℕ → ℝ} {c M : ℝ} (h0 : ∀ R k, 0 ≤ g R k) (hM : ∀ R k, g R k ≤ M)
    (hup : ∀ R, ∀ᶠ k in atTop, g R k ≤ c) (R₀ : ℕ)
    (hlow : ∀ δ : ℝ, 0 < δ → ∃ᶠ k in atTop, c - δ ≤ g R₀ k) :
    IsLUB (Set.range fun R => limsup (g R) atTop) c := by
  refine ⟨?_, fun x hx => ?_⟩
  · rintro _ ⟨R, rfl⟩
    exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (h0 R)) (hup R)
  · rw [← limsup_eq_of_bounds (h0 R₀) (hM R₀) (hup R₀) hlow]
    exact hx ⟨R₀, rfl⟩

end Abstract

/-! ## The regime of the constructions -/

section Regime

/-- `L/c → 0` for `L = ⌈log₂(2ec)⌉ + 2`: "we can arrange `d/n` as small as desired". -/
theorem tendsto_widthRatio_div :
    Tendsto (fun c : ℕ => (widthRatio c : ℝ) / c) atTop (𝓝 0) := by
  have hlog : Tendsto (fun c : ℕ => Real.log c / c) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    refine this.congr fun c => ?_
    simp
  have hconst : Tendsto (fun c : ℕ => (Real.log (2 * Real.exp 1) / Real.log 2 + 3) / c) atTop
      (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hsum := hconst.add (hlog.div_const (Real.log 2))
  rw [zero_add, zero_div] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun c => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with c hc
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h0 : 0 ≤ Real.logb 2 (2 * Real.exp 1 * c) :=
    Real.logb_nonneg one_lt_two (by nlinarith)
  have hL : (widthRatio c : ℝ) ≤ Real.logb 2 (2 * Real.exp 1 * c) + 3 := by
    unfold widthRatio
    push_cast
    have := Nat.ceil_lt_add_one h0
    linarith
  have he : Real.logb 2 (2 * Real.exp 1 * c) =
      Real.log (2 * Real.exp 1) / Real.log 2 + Real.log c / Real.log 2 := by
    rw [Real.logb, Real.log_mul (by positivity) (by positivity), add_div]
  calc (widthRatio c : ℝ) / c ≤ (Real.logb 2 (2 * Real.exp 1 * c) + 3) / c :=
        div_le_div_of_nonneg_right hL (by positivity)
    _ = (Real.log (2 * Real.exp 1) / Real.log 2 + 3) / c + Real.log c / c / Real.log 2 := by
        rw [he]
        field_simp
        ring

/-- The loss of the constructions at `x = L/c`: `x/2 + ℓ √(x ln 2 / 4)`; for `n = 2ck` sites and
`d = Lk` bits it is `d/n + ℓ √(d ln 2 / (2n))`. -/
def errAt (ℓ x : ℝ) : ℝ := x / 2 + ℓ * √(x * Real.log 2 / 4)

/-- The loss tends to `0` as `c → ∞`. -/
theorem tendsto_errAt (ℓ : ℝ) :
    Tendsto (fun c : ℕ => errAt ℓ ((widthRatio c : ℝ) / c)) atTop (𝓝 0) := by
  have hc : Continuous (errAt ℓ) := by
    unfold errAt
    exact (continuous_id.div_const 2).add (continuous_const.mul
      (Real.continuous_sqrt.comp ((continuous_id.mul continuous_const).div_const 4)))
  have h0 : errAt ℓ 0 = 0 := by simp [errAt]
  have := (hc.tendsto 0).comp tendsto_widthRatio_div
  rwa [h0] at this

/-- For every `δ > 0` there are arbitrarily large `c ≥ 1` with loss below `δ`. -/
theorem exists_regime (ℓ : ℝ) {δ : ℝ} (hδ : 0 < δ) (c₀ : ℕ) :
    ∃ c, c₀ ≤ c ∧ 1 ≤ c ∧ errAt ℓ ((widthRatio c : ℝ) / c) < δ := by
  obtain ⟨c, hc, hlt⟩ := ((eventually_ge_atTop (max c₀ 1)).and
    ((tendsto_errAt ℓ).eventually (gt_mem_nhds hδ))).exists
  exact ⟨c, (le_max_left _ _).trans hc, (le_max_right _ _).trans hc, hlt⟩

/-- `d/n = (L/c)/2` for `d = Lk`, `n = 2ck`. -/
theorem ratio_eq {c k : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) :
    ((widthRatio c * k : ℕ) : ℝ) / (2 * (c * k : ℕ)) = (widthRatio c : ℝ) / c / 2 := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast
  field_simp

/-- `d ln 2 / (2n) = (L/c) ln 2 / 4` for `d = Lk`, `n = 2ck`. -/
theorem sqrtArg_eq {c k : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) :
    ((widthRatio c * k : ℕ) : ℝ) * Real.log 2 / (2 * (2 * (c * k : ℕ))) =
      (widthRatio c : ℝ) / c * Real.log 2 / 4 := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast
  field_simp
  ring

theorem two_le_widthRatio (c : ℕ) : 2 ≤ widthRatio c := by
  unfold widthRatio
  omega

/-- `2^{-Lk} ≤ 2^{-k}`. -/
theorem inv_two_pow_widthRatio_le (c k : ℕ) :
    ((2 : ℝ) ^ (widthRatio c * k))⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := by
  refine inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two ?_)
  have := two_le_widthRatio c
  nlinarith

theorem eventually_inv_two_pow_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ((2 : ℝ) ^ k)⁻¹ ≤ η := by
  have h : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact (h.eventually (ge_mem_nhds hη))

end Regime

/-! ## Families containing a graph of every size -/

section Families

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {Bk : ℕ → SignalBudget}

omit [∀ i, DecidableEq (V i)] in
/-- **The shift family, along the budget.** If the family contains a graph of every size and the
budgets supply `Lk` fair bits infinitely often for every `L`, then for every `δ > 0`, along
infinitely many `k` some graph of the family with `n` sites and some `d` with `d/n < δ` satisfy
Lemma 7 at width `k`, under the budget `B_k`. -/
theorem frequently_shift (hsize : ∀ n : ℕ, 0 < n → ∃ i, Fintype.card (V i) = n)
    (hB : ∀ L : ℕ, ∃ᶠ k in atTop, AllowsBits (Bk k) (L * k)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ k in atTop, ∃ i d, AllowsBits (Bk k) d ∧
      ∑ j ∈ Icc 1 k, (Fintype.card (V i)).choose j < 2 ^ d ∧
      (d : ℝ) / Fintype.card (V i) < δ := by
  obtain ⟨c, -, hc1, herr⟩ := exists_regime 0 hδ 0
  refine (hB (widthRatio c)).mp ((eventually_ge_atTop 1).mono fun k hk hA => ?_)
  obtain ⟨i, hi⟩ := hsize (2 * (c * k)) (by positivity)
  refine ⟨i, widthRatio c * k, hA, by rw [hi]; exact sum_choose_lt_widthRatio hc1 hk, ?_⟩
  rw [hi]
  have e := ratio_eq hc1 hk
  push_cast at e ⊢
  rw [e]
  simpa [errAt] using herr

variable [∀ i, Nonempty (V i)]

/-- **Theorem 10, the optima `M`, `D` and `P_α`.** On every family containing a graph of each
size (all paths and all edgeless graphs in particular), for `0 < p ≤ 1/2`, under budgets that
allow a constant signal and supply `Lk` fair bits for infinitely many `k` (for every `L`), the
value of (limits) is `C₁` for the memory and the entropy-rate ambiguity and `C_α` for the
prediction risk at every order `0 < α ≤ ∞`. -/
theorem theorem10_common (G : ∀ i, SimpleGraph (V i))
    (hsize : ∀ n : ℕ, 0 < n → ∃ i, Fintype.card (V i) = n) (hB1 : ∀ k, Bk k 1 pointLaw)
    (hB : ∀ L : ℕ, ∃ᶠ k in atTop, AllowsBits (Bk k) (L * k)) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        memSh (G i) p (Bk k) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        gapSh (G i) p (Bk k) R k) atTop) (Upper.capOne p) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        predSh (G i) p (Bk k) R k α) atTop) (capAlpha α p) := by
  have hp1 : p < 1 := by linarith
  have hC := Upper.capOne_nonneg p
  have hCα := capAlpha_nonneg hp0.le hp1.le hα
  have hC1 : capAlpha 1 p = Upper.capOne p := capAlpha_one_eq p
  have mle : ∀ R k i, memSh (G i) p (Bk k) R k ≤ Upper.capOne p := fun R k i =>
    Edge.memSh_le (G i) R p (Bk k) hp0 hp1 k
  have gle : ∀ R k i, gapSh (G i) p (Bk k) R k ≤ Upper.capOne p := fun R k i =>
    Edge.gapSh_le (G i) R p (Bk k) k
  have ple : ∀ R k i, predSh (G i) p (Bk k) R k α ≤ capAlpha α p := fun R k i =>
    Edge.predSh_le (G i) R p (Bk k) hp0.le hp1.le k hα
  refine ⟨isLUB_limsup (M := Upper.capOne p)
      (fun R k => familySup_nonneg fun i => memSh_nonneg hp0 hp1 (hB1 k))
      (fun R k => familySup_le hC (mle R k)) (fun R => Eventually.of_forall fun k =>
        familySup_le hC (mle R k)) 0 fun δ hδ => ?_,
    isLUB_limsup (M := Upper.capOne p)
      (fun R k => familySup_nonneg fun i => gapSh_nonneg hp0.le hp1.le (hB1 k))
      (fun R k => familySup_le hC (gle R k)) (fun R => Eventually.of_forall fun k =>
        familySup_le hC (gle R k)) 0 fun δ hδ => ?_,
    isLUB_limsup (M := capAlpha α p)
      (fun R k => familySup_nonneg fun i => predSh_nonneg)
      (fun R k => familySup_le hCα (ple R k)) (fun R => Eventually.of_forall fun k =>
        familySup_le hCα (ple R k)) 0 fun δ hδ => ?_⟩
  · refine (frequently_shift hsize hB hδ).mono fun k ⟨i, d, hA, hdk, hd⟩ => ?_
    have h1 := le_memSh_shift (G i) 0 hdk hp0 hp1
    have h2 := memSh_mono (G := G i) (R := 0) (k := k) hp0 hp1 bitBudget_one hA
    have h3 := le_familySup (mle 0 k) i
    rw [hC1] at h1
    linarith
  · refine (frequently_shift hsize hB hδ).mono fun k ⟨i, d, hA, hdk, hd⟩ => ?_
    have h1 := Thm10.le_gapSh_shift (G i) 0 hdk hp0 hp1
    have h2 := gapSh_mono (G := G i) (R := 0) (k := k) hp0.le hp1.le bitBudget_one hA
    have h3 := le_familySup (gle 0 k) i
    rw [hC1] at h1
    linarith
  · refine (frequently_shift hsize hB hδ).mono fun k ⟨i, d, hA, hdk, hd⟩ => ?_
    have h1 := le_predSh_shift (G i) 0 hdk hp0 hp1 hα
    have h2 := predSh_mono (G := G i) (R := 0) (k := k) hp0.le hp1.le hα hA
    have h3 := le_familySup (ple 0 k) i
    linarith

omit [∀ i, Nonempty (V i)] in
/-- **Half reset, along the budget.** On a family of edgeless graphs containing a graph of each
size, for budgets supplying `Lk` fair bits infinitely often, every radius `R` and `δ > 0`: for
infinitely many `k` some graph of the family has `asymCoinSh ≥ Γ/2 - δ` and `asymSh ≥ Γ/2 - δ`
under the budget `B_k`. -/
theorem frequently_halfReset (hsize : ∀ n : ℕ, 0 < n → ∃ i, Fintype.card (V i) = n)
    (hB : ∀ L : ℕ, ∃ᶠ k in atTop, AllowsBits (Bk k) (L * k)) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ k in atTop, ∃ i, Upper.asymConst p / 2 - δ ≤ asymCoinSh (⊥ : SimpleGraph (V i)) p (Bk k) R k
      ∧ Upper.asymConst p / 2 - δ ≤ asymSh (⊥ : SimpleGraph (V i)) p (Bk k) R k := by
  set Γ := Upper.asymConst p with hΓdef
  set ℓ := Upper.logOdds p
  have hΓ : 0 ≤ Γ := Upper.asymConst_nonneg hp0 hp
  set η := δ / (3 * (Γ + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηΓ : η * Γ ≤ δ / 3 := by
    rw [hηdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨c₀, hc₀⟩ := lemma11_halfReset_edgeless hη hp0 hp
  obtain ⟨c, hc, hc1, herr⟩ := exists_regime ℓ (δ := δ / 3) (by positivity) c₀
  obtain ⟨k₀, hk₀⟩ := hc₀ c hc
  refine (hB (widthRatio c)).mp (((eventually_ge_atTop (max k₀ 1)).and
    (eventually_inv_two_pow_le hη)).mono fun k ⟨hk, hk2⟩ hA => ?_)
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨i, hi⟩ := hsize (2 * (c * k)) (by positivity)
  obtain ⟨h1, h2⟩ := hk₀ k ((le_max_left _ _).trans hk) (V i) hi R
  have m1 := asymCoinSh_mono (G := (⊥ : SimpleGraph (V i))) (R := R) (k := k) hp0 hp
    bitBudget_one hA
  have m2 := asymSh_mono (G := (⊥ : SimpleGraph (V i))) (R := R) (k := k) hp0 hp
    bitBudget_one hA
  -- the bound is at least `Γ/2 - δ`
  set x := ((2 : ℝ) ^ (widthRatio c * k))⁻¹
  have hx0 : 0 ≤ x := by positivity
  have hxη : x ≤ η := (inv_two_pow_widthRatio_le c k).trans hk2
  have he : ((widthRatio c * k : ℕ) : ℝ) / (2 * (c * k : ℕ)) +
      ℓ * √(((widthRatio c * k : ℕ) : ℝ) * Real.log 2 / (2 * (2 * (c * k : ℕ)))) =
      errAt ℓ ((widthRatio c : ℝ) / c) := by
    rw [ratio_eq hc1 hk1, sqrtArg_eq hc1 hk1, errAt]
  have key : Γ / 2 - η * Γ - x * Γ / 2 ≤ (1 - x) * (1 / 2 - η) * Γ := by
    nlinarith [mul_nonneg (mul_nonneg hx0 hη.le) hΓ]
  have hxΓ : x * Γ ≤ η * Γ := mul_le_mul_of_nonneg_right hxη hΓ
  refine ⟨i, ?_, ?_⟩ <;> linarith

/-- **Theorem 10, edgeless graphs: `A = Γ/2`.** On every family of edgeless graphs containing a
graph of each size, for `0 < p ≤ 1/2`, under budgets that allow a constant signal and supply `Lk`
fair bits for infinitely many `k` (for every `L`), the value of (limits) for the time asymmetry
is `Γ/2`, with `Δ_k = 0` and with coin records, and the `limsup` is `Γ/2` at every radius. -/
theorem theorem10_edgeless_asym (hsize : ∀ n : ℕ, 0 < n → ∃ i, Fintype.card (V i) = n)
    (hB1 : ∀ k, Bk k 1 pointLaw) (hB : ∀ L : ℕ, ∃ᶠ k in atTop, AllowsBits (Bk k) (L * k))
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        asymSh (⊥ : SimpleGraph (V i)) p (Bk k) R k) atTop) (Upper.asymConst p / 2) ∧
      IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        asymCoinSh (⊥ : SimpleGraph (V i)) p (Bk k) R k) atTop) (Upper.asymConst p / 2) := by
  have hΓ : 0 ≤ Upper.asymConst p / 2 := by linarith [Upper.asymConst_nonneg hp0 hp]
  have ale : ∀ R k i, asymSh (⊥ : SimpleGraph (V i)) p (Bk k) R k ≤ Upper.asymConst p / 2 :=
    fun R k i => (Edge.edgelessSh_le R k hp0 hp (Bk k) one_ne_zero).2.2.2.1
  have cle : ∀ R k i, asymCoinSh (⊥ : SimpleGraph (V i)) p (Bk k) R k ≤
      Upper.asymConst p / 2 :=
    fun R k i => (Edge.edgelessSh_le R k hp0 hp (Bk k) one_ne_zero).2.2.2.2
  refine ⟨isLUB_limsup (M := Upper.asymConst p / 2)
      (fun R k => familySup_nonneg fun i => asymSh_nonneg hp0 hp (hB1 k))
      (fun R k => familySup_le hΓ (ale R k)) (fun R => Eventually.of_forall fun k =>
        familySup_le hΓ (ale R k)) 0 fun δ hδ => ?_,
    isLUB_limsup (M := Upper.asymConst p / 2)
      (fun R k => familySup_nonneg fun i => asymCoinSh_nonneg hp0 hp (hB1 k))
      (fun R k => familySup_le hΓ (cle R k)) (fun R => Eventually.of_forall fun k =>
        familySup_le hΓ (cle R k)) 0 fun δ hδ => ?_⟩
  · refine (frequently_halfReset hsize hB hp0 hp 0 hδ).mono fun k ⟨i, _, h⟩ => ?_
    exact h.trans (le_familySup (ale 0 k) i)
  · refine (frequently_halfReset hsize hB hp0 hp 0 hδ).mono fun k ⟨i, h, _⟩ => ?_
    exact h.trans (le_familySup (cle 0 k) i)

end Families

end Irrev.Share.Thm10
