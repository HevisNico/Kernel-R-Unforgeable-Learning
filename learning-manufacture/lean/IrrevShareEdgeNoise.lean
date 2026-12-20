import IrrevShareEdgeSym

/-!
# The final noise: `M ≤ C_1`, `D ≤ C_1` and `P_α ≤ C_α` for shared systems

"When does shared randomness change what a graph can hide?", section "Bounds common to both
families":

> The final noise gives the first three upper bounds.

and section "Predicting when the source has a tiny tail":

> Uniform prediction always costs at most `C_α` per site by the final flips.

Averaging over the signal, a shared system has the kernel `P(y | x) = ∑_z Q(z | x) Pr[z ⊕ E = y]`
(`isSharedSystem_noisy`): every row `P_x` is a mixture of translates of the law of the flips `E`.
Rényi entropies of every order are quasi-concave, so `H_α(P_x) ≥ H_α(E) = n H_α(p)`. With `α = 1`
this gives `H(Y | X) ≥ n h(p)`, hence `h(p) ≤ H(Y | X) / n ≤ 1` and `I(X; Y) / n ≤ 1 - h(p)`;
for every order it bounds the cost of the uniform predictor by `n - n H_α(p) = n C_α`.
No locality, panel or budget is used.

## Definitions
* `mixLaw w μ`: the mixture `∑_s w_s μ_s` of a family of laws.
* `zmodBool c`: the relabelling `b ↦ c ⊕ b` of a bit of `ZMod 2` as a Boolean.

## Main results
* `le_renyiEnt_mixLaw`: quasi-concavity, `H_α(∑_s w_s μ_s) ≥ min_s H_α(μ_s)` for every order.
* `renyiEnt_flipLaw`: `H_α(Pr[z ⊕ E = ·]) = n H_α(p)`.
* `renyiEnt_noisyKernel_ge`: `H_α(P_x) ≥ n H_α(p)` after the final noise.
* `binEntBits_le_entropyRate`, `entropyRate_le_one`, `abs_entropyRate_sub_le`: for any two shared
  systems `|H(Y₁ | X₁) - H(Y₂ | X₂)| / n ≤ C_1`, whatever their panels.
* `memoryRate_le_capOne`: `I(X; Y) / n ≤ C_1`.
* `renyiDiv_unifLaw_le`: the uniform predictor costs at most `n C_α` at every input.
* `memSh_le`, `gapSh_le`, `predSh_le`: `M_{R,k}(G) ≤ C_1`, `D_{R,k}(G) ≤ C_1` and
  `P_{α,R,k}(G) ≤ C_α` for every graph, radius, budget `k` and signal budget.
-/

noncomputable section

namespace Irrev.Share.Edge

open Finset Irrev Irrev.Positive Irrev.Cap Irrev.Cap.Upper
open scoped ENNReal

/-! ## Quasi-concavity of Rényi entropies -/

section Mixture

variable {S Ω : Type*} [Fintype S] [Fintype Ω]

/-- The mixture `∑_s w_s μ_s`. -/
def mixLaw (w : S → ℝ) (μ : S → Ω → ℝ) (y : Ω) : ℝ := ∑ s, w s * μ s y

variable {w : S → ℝ} {μ : S → Ω → ℝ}

theorem mixLaw_isLaw (hw : IsLaw w) (hμ : ∀ s, IsLaw (μ s)) : IsLaw (mixLaw w μ) where
  nonneg y := sum_nonneg fun s _ => mul_nonneg (hw.nonneg s) ((hμ s).nonneg y)
  sum_eq_one := by
    unfold mixLaw
    rw [sum_comm, sum_congr rfl fun s _ => by rw [← mul_sum, (hμ s).sum_eq_one, mul_one]]
    exact hw.sum_eq_one

/-- **Quasi-concavity.** A mixture of laws of Rényi entropy at least `h` has Rényi entropy at
least `h`, for every order `0 < α ≤ ∞`. -/
theorem le_renyiEnt_mixLaw (hw : IsLaw w) (hμ : ∀ s, IsLaw (μ s)) {α : ℝ≥0∞} (hα : α ≠ 0)
    {h : ℝ} (hh : ∀ s, h ≤ renyiEnt α (μ s)) : h ≤ renyiEnt α (mixLaw w μ) := by
  have hm := mixLaw_isLaw hw hμ
  have hav : ∀ c : ℝ, ∑ s, w s * c = c := fun c => by rw [← sum_mul, hw.sum_eq_one, one_mul]
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · -- the largest atom
    simp only [renyiEnt_top] at hh ⊢
    have ht : ∀ s y, μ s y ≤ (2 : ℝ) ^ (-h) := by
      intro s y
      have h2 : Real.logb 2 (maxAtom (μ s)) ≤ -h := by linarith [hh s]
      rw [Real.logb_le_iff_le_rpow one_lt_two (maxAtom_pos (hμ s))] at h2
      exact (le_maxAtom (μ s) y).trans h2
    have hmax : maxAtom (mixLaw w μ) ≤ (2 : ℝ) ^ (-h) := by
      have := Predict.law_nonempty hm
      refine ciSup_le fun y => ?_
      calc mixLaw w μ y ≤ ∑ s, w s * (2 : ℝ) ^ (-h) :=
            sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ht s y) (hw.nonneg s)
        _ = (2 : ℝ) ^ (-h) := hav _
    have h3 := Real.logb_le_logb_of_le one_lt_two (maxAtom_pos hm) hmax
    rw [Real.logb_rpow two_pos (by norm_num)] at h3
    linarith
  · -- Shannon entropy is concave
    simp only [renyiEnt_one, shannon] at hh ⊢
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have e : ∀ ν : Ω → ℝ, -∑ y, ν y * Real.logb 2 (ν y) =
        -(∑ y, ν y * Real.log (ν y)) / Real.log 2 := by
      intro ν
      unfold Real.logb
      rw [neg_div, sum_div]
      simp only [mul_div_assoc]
    have hs : ∀ s, ∑ y, μ s y * Real.log (μ s y) ≤ -(h * Real.log 2) := by
      intro s
      have h1 := hh s
      rw [e, le_div_iff₀ hl] at h1
      linarith
    have hJ : ∀ y, mixLaw w μ y * Real.log (mixLaw w μ y) ≤
        ∑ s, w s * (μ s y * Real.log (μ s y)) := by
      intro y
      have := Real.convexOn_mul_log.map_sum_le (t := univ) (w := w) (p := fun s => μ s y)
        (fun s _ => hw.nonneg s) hw.sum_eq_one fun s _ => Set.mem_Ici.2 ((hμ s).nonneg y)
      simpa only [smul_eq_mul, mixLaw] using this
    have hsum : ∑ y, mixLaw w μ y * Real.log (mixLaw w μ y) ≤ -(h * Real.log 2) :=
      calc ∑ y, mixLaw w μ y * Real.log (mixLaw w μ y)
          ≤ ∑ y, ∑ s, w s * (μ s y * Real.log (μ s y)) := sum_le_sum fun y _ => hJ y
        _ = ∑ s, w s * ∑ y, μ s y * Real.log (μ s y) := by
            rw [sum_comm]
            simp only [mul_sum]
        _ ≤ ∑ s, w s * -(h * Real.log 2) :=
            sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (hw.nonneg s)
        _ = -(h * Real.log 2) := hav _
    rw [e, le_div_iff₀ hl]
    linarith
  · -- orders below one: the power sum is concave
    simp only [renyiEnt_ofReal ha0 ha1.ne] at hh ⊢
    have hc : 0 < 1 - a := by linarith
    have hs : ∀ s, (2 : ℝ) ^ ((1 - a) * h) ≤ entSum a (μ s) := by
      intro s
      have h1 := hh s
      rw [inv_mul_eq_div, le_div_iff₀ hc] at h1
      rw [← Real.le_logb_iff_rpow_le one_lt_two (entSum_pos (hμ s) a)]
      linarith
    have hJ : ∑ s, w s * entSum a (μ s) ≤ entSum a (mixLaw w μ) := by
      unfold entSum
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      have := (Real.concaveOn_rpow ha0.le ha1.le).le_map_sum (t := univ) (w := w)
        (p := fun s => μ s y) (fun s _ => hw.nonneg s) hw.sum_eq_one
        fun s _ => Set.mem_Ici.2 ((hμ s).nonneg y)
      simpa only [smul_eq_mul, mixLaw] using this
    have hlow : (2 : ℝ) ^ ((1 - a) * h) ≤ entSum a (mixLaw w μ) := by
      refine le_trans ?_ hJ
      calc (2 : ℝ) ^ ((1 - a) * h) = ∑ s, w s * (2 : ℝ) ^ ((1 - a) * h) := (hav _).symm
        _ ≤ ∑ s, w s * entSum a (μ s) :=
            sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (hw.nonneg s)
    have h2 := (Real.le_logb_iff_rpow_le one_lt_two (entSum_pos hm a)).2 hlow
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  · -- orders above one: the power sum is convex
    simp only [renyiEnt_ofReal (by linarith : 0 < a) ha1.ne'] at hh ⊢
    have hc : 1 - a < 0 := by linarith
    have hs : ∀ s, entSum a (μ s) ≤ (2 : ℝ) ^ ((1 - a) * h) := by
      intro s
      have h1 := hh s
      rw [inv_mul_eq_div, le_div_iff_of_neg hc] at h1
      rw [← Real.logb_le_iff_le_rpow one_lt_two (entSum_pos (hμ s) a)]
      linarith
    have hJ : entSum a (mixLaw w μ) ≤ ∑ s, w s * entSum a (μ s) := by
      unfold entSum
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      have := (convexOn_rpow ha1.le).map_sum_le (t := univ) (w := w)
        (p := fun s => μ s y) (fun s _ => hw.nonneg s) hw.sum_eq_one
        fun s _ => Set.mem_Ici.2 ((hμ s).nonneg y)
      simpa only [smul_eq_mul, mixLaw] using this
    have hup : entSum a (mixLaw w μ) ≤ (2 : ℝ) ^ ((1 - a) * h) := by
      refine hJ.trans ?_
      calc ∑ s, w s * entSum a (μ s) ≤ ∑ s, w s * (2 : ℝ) ^ ((1 - a) * h) :=
            sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (hw.nonneg s)
        _ = (2 : ℝ) ^ ((1 - a) * h) := hav _
    have h2 := (Real.logb_le_iff_le_rpow one_lt_two (entSum_pos hm a)).2 hup
    rw [inv_mul_eq_div, le_div_iff_of_neg hc]
    linarith

end Mixture

/-! ## The entropy of the final noise -/

section Flips

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ}

/-- The relabelling `b ↦ c ⊕ b` of a bit of `ZMod 2` as a Boolean. -/
def zmodBool (c : Bool) : ZMod 2 ≃ Bool where
  toFun b := xor c (decide (b = 1))
  invFun y := if xor c y then 1 else 0
  left_inv b := by fin_cases b <;> cases c <;> rfl
  right_inv y := by cases y <;> cases c <;> rfl

/-- The flips carry Rényi entropy `n H_α(p)` of every order. -/
theorem renyiEnt_flipLaw (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Config V) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α (flipLaw p z) = Fintype.card V * renyiEnt α (bitLaw p) := by
  let e : (V → ZMod 2) ≃ Config V := Equiv.piCongrRight fun v => zmodBool (z v)
  have h : flipLaw p z ∘ e = piLaw fun _ : V => bitLaw p := by
    funext b
    refine prod_congr rfl fun v _ => ?_
    show flipProb p (xor (z v) (xor (z v) (decide (b v = 1)))) = bitLaw p (b v)
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    unfold flipProb bitLaw
    by_cases hb : b v = 1 <;> simp [hb]
  rw [← renyiEnt_comp_equiv e, h, renyiEnt_piLaw (fun _ => bitLaw_isLaw hp0 hp1) hα, sum_const,
    card_univ, nsmul_eq_mul]

variable {Q : Config V → Config V → ℝ}

/-- **The final noise.** After the flips, every row has Rényi entropy at least `n H_α(p)`. -/
theorem renyiEnt_noisyKernel_ge (hQ : IsMarkov Q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Config V)
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    Fintype.card V * renyiEnt α (bitLaw p) ≤ renyiEnt α (noisyKernel Q p x) :=
  le_renyiEnt_mixLaw (w := Q x) (μ := flipLaw p) ⟨hQ.nonneg x, hQ.sum_eq_one x⟩
    (fun z => ⟨flipLaw_nonneg hp0 hp1 z, sum_flipLaw p z⟩) hα
    fun z => (renyiEnt_flipLaw hp0 hp1 z hα).ge

end Flips

/-! ## Shared systems -/

section Shared

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ} {p : ℝ}
  {B : SignalBudget} {P : Config V → Config V → ℝ} {π : Config V → ℝ}

theorem isSharedSystem_stationary (h : IsSharedSystem G R p B P π) : IsStationary P π := by
  obtain ⟨_, _, _, -, -, -, -, hπ⟩ := h
  exact hπ

theorem isSharedSystem_row (h : IsSharedSystem G R p B P π) (x : Config V) : IsLaw (P x) := by
  obtain ⟨⟨hp0, hp1⟩, Q, hQ, rfl, -⟩ := isSharedSystem_noisy h
  exact ⟨noisyKernel_nonneg hQ hp0 hp1 x, sum_noisyKernel hQ x⟩

/-- `H(Y | X) / n ≤ 1`. -/
theorem entropyRate_le_one (h : IsSharedSystem G R p B P π) : entropyRate P π ≤ 1 := by
  have hπ := isSharedSystem_stationary h
  have hrow := isSharedSystem_row h
  unfold entropyRate
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast hn)]
    exact condEntropy_le_card hπ (fun x => (hrow x).nonneg) fun x => (hrow x).sum_eq_one

/-- **The final noise and the entropy rate**: `H(Y | X) / n ≥ h(p)`. -/
theorem binEntBits_le_entropyRate [Nonempty V] (h : IsSharedSystem G R p B P π) :
    binEntBits p ≤ entropyRate P π := by
  have hπ := isSharedSystem_stationary h
  obtain ⟨⟨hp0, hp1⟩, Q, hQ, rfl, -⟩ := isSharedSystem_noisy h
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hH : ∀ x, (Fintype.card V : ℝ) * binEntBits p ≤
      -∑ y, noisyKernel Q p x y * Real.logb 2 (noisyKernel Q p x y) := fun x => by
    have := renyiEnt_noisyKernel_ge hQ hp0 hp1 x one_ne_zero
    rwa [renyiEnt_one_bitLaw, ← binEntBits_eq, renyiEnt_one, shannon] at this
  unfold entropyRate condEntropy
  rw [le_div_iff₀ hn]
  calc binEntBits p * Fintype.card V = ∑ x, π x * (Fintype.card V * binEntBits p) := by
        rw [← sum_mul, hπ.isLaw.sum_eq_one]; ring
    _ ≤ ∑ x, π x * -∑ y, noisyKernel Q p x y * Real.logb 2 (noisyKernel Q p x y) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hH x) (hπ.isLaw.nonneg x)
    _ = -∑ x, ∑ y, jointLaw (noisyKernel Q p) π x y * Real.logb 2 (noisyKernel Q p x y) := by
        simp only [jointLaw, mul_sum, mul_assoc, ← sum_neg_distrib, mul_neg]

/-- **Entropy gaps** (unconditionally): two shared systems with the same `p`, whatever their
panels, have `|H(Y₁ | X₁) - H(Y₂ | X₂)| / n ≤ C_1 = 1 - h(p)`. -/
theorem abs_entropyRate_sub_le {R₂ : ℕ} {G₂ : SimpleGraph V} {B₂ : SignalBudget}
    {P₂ : Config V → Config V → ℝ} {π₂ : Config V → ℝ} (h₁ : IsSharedSystem G R p B P π)
    (h₂ : IsSharedSystem G₂ R₂ p B₂ P₂ π₂) :
    |entropyRate P π - entropyRate P₂ π₂| ≤ capOne p := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have e : ∀ (P' : Config V → Config V → ℝ) π', entropyRate P' π' = 0 := fun _ _ => by
      rw [entropyRate, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    rw [e, e, sub_zero, abs_zero]
    exact capOne_nonneg p
  have a₁ := binEntBits_le_entropyRate h₁
  have a₂ := binEntBits_le_entropyRate h₂
  have b₁ := entropyRate_le_one h₁
  have b₂ := entropyRate_le_one h₂
  unfold capOne
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Memory**: `I(X; Y) / n ≤ C_1 = 1 - h(p)` for every shared system with `0 < p < 1`. -/
theorem memoryRate_le_capOne (h : IsSharedSystem G R p B P π) (hp0 : 0 < p) (hp1 : p < 1) :
    memoryRate P π ≤ capOne p := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [memoryRate, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    exact capOne_nonneg p
  have hb := binEntBits_le_entropyRate h
  have hπ := isSharedSystem_stationary h
  obtain ⟨-, Q, hQ, rfl, -⟩ := isSharedSystem_noisy h
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hout := outEntropy_le hπ
  unfold memoryRate
  rw [mutualInfo_eq hπ (noisyKernel_pos hQ hp0 hp1), div_le_iff₀ hn]
  unfold entropyRate at hb
  rw [le_div_iff₀ hn] at hb
  unfold capOne
  linarith

/-- **Uniform prediction** costs at most `n C_α` at every input of a shared system. -/
theorem renyiDiv_unifLaw_le (h : IsSharedSystem G R p B P π) {α : ℝ≥0∞} (hα : α ≠ 0)
    (x : Config V) :
    renyiDiv α (P x) (unifLaw (Config V)) ≤ ENNReal.ofReal (Fintype.card V * capAlpha α p) := by
  have hrow := isSharedSystem_row h x
  obtain ⟨⟨hp0, hp1⟩, Q, hQ, rfl, -⟩ := isSharedSystem_noisy h
  rw [renyiDiv_unifLaw hrow hα, logb_card_config]
  refine ENNReal.ofReal_le_ofReal ?_
  have := renyiEnt_noisyKernel_ge hQ hp0 hp1 x hα
  unfold capAlpha
  linarith

variable (G p B R)

/-- **`M_{R,k}(G) ≤ C_1`** for every budget `k` and signal budget, with `0 < p < 1`. -/
theorem memSh_le (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) : memSh G p B R k ≤ capOne p :=
  Real.sSup_le (fun _ ⟨_, _, h, _, hm⟩ => hm ▸ memoryRate_le_capOne h hp0 hp1) (capOne_nonneg p)

/-- **`D_{R,k}(G) ≤ C_1`** for every budget `k` and signal budget. -/
theorem gapSh_le (k : ℕ) : gapSh G p B R k ≤ capOne p :=
  Real.sSup_le (fun _ ⟨_, _, _, _, h₁, h₂, _, hd⟩ => hd ▸ abs_entropyRate_sub_le h₁ h₂)
    (capOne_nonneg p)

/-- **`P_{α,R,k}(G) ≤ C_α`** for every order `0 < α ≤ ∞`, budget `k` and signal budget: the
uniform predictor. -/
theorem predSh_le [Nonempty V] (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) {α : ℝ≥0∞} (hα : α ≠ 0) :
    predSh G p B R k α ≤ capAlpha α p := by
  have hc := capAlpha_nonneg hp0 hp1 hα
  have h := predRisk_le_of_predictor (k := k) (α := α) (C := IsSharedSystem G R p B)
    (fun _ _ => unifLaw (Config V)) fun P π hP x =>
      ⟨unifLaw_isLaw, renyiDiv_unifLaw_le hP hα x⟩
  have e : ENNReal.ofReal (Fintype.card V * capAlpha α p) / Fintype.card V =
      ENNReal.ofReal (capAlpha α p) := by
    rw [mul_comm, ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  rw [e] at h
  unfold predSh
  exact ENNReal.toReal_le_of_le_ofReal hc h

end Shared

end Irrev.Share.Edge
