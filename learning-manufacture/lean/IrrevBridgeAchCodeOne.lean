import IrrevBridgeAchCodeAsymp

/-! # Coding for one deadline (attainability in Theorem 1)

Sections "Initial sets that meet the budget", "Coding for several readout times" and "Packing with
a common mask in both tests" of the bridge paper for a single deadline `T = Δ` (`L = 1`): a random
codebook of `M = ⌊2^{rN}⌋ + 1` uniform words `D a`, the prepared set `D a + 𝒜` with
`𝒜 = W + 𝒮` (`𝒮` the Hamming sphere of radius `⌊N β₀⌋`), and the decoder that accepts a codeword
`C` if some trial mask `w ∈ W` puts `y ⊕ w` within `N(p_T * β₀ ± δ)` of `C` and within
`N(1/2 ± δ)` of `0` (the parent at the top level), and returns the unique candidate.

`code_one`: for `0 < p < 1/2`, `0 ≤ β₀ ≤ 1/2`, a rate `r ≥ 0` and a slack `ξ > 0` with
`r + ξ ≤ 1 - h(p_Δ * β₀)`, there is `κ > 0` such that for every `ε > 0`, eventually in
`N = |ι|`, for every mask space `W` of dimension at most `κ N`, there are `M ≥ 2^{rN}` words,
prepared sets of a common size `c ≥ 2^{N (h(β₀) - ξ)}` and decoders with effective error at
most `ε`. The three estimates `SphereLB`, `BallUB`, `HoeffdingWt` are hypotheses.
-/

noncomputable section

namespace Irrev.Bridge.Ach

open Finset Real Irrev.Cap.Upper Filter Topology

section Common

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `level_bound` with the sibling term bounded directly. -/
theorem level_bound' (hH : HoeffdingWt) (W : Submodule (ZMod 2) (Word ι)) {α : Type*}
    [Fintype α] [DecidableEq α] (a : α) {r γ δ a₀ a₁ σ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ) (hσ0 : 0 ≤ σ) {w₀ s : Word ι} (hw₀ : w₀ ∈ W)
    (h₀ : |mean (Fintype.card ι) (wt s) r - Fintype.card ι * a₀| ≤ δ * Fintype.card ι / 2)
    (h₁ : |mean (Fintype.card ι) (wt s) (bconv γ r) - Fintype.card ι * a₁| ≤
      δ * Fintype.card ι / 2)
    (hσ : ∀ Z : Word ι, |(wt Z : ℝ) - Fintype.card ι * a₁| ≤ δ * Fintype.card ι →
      ((Fintype.card α : ℝ) - 1) * Nat.card W * ∑ x, bern γ x *
        (if |(wt (Z - x) : ℝ) - Fintype.card ι * a₀| ≤ δ * Fintype.card ι then 1 else 0) ≤ σ) :
    ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n *
        (if pick (fun b => Accepts W δ a₀ a₁ (D a + (w₀ + s) + n) 0 (D b)) = some a then 0
          else 1) ≤
      4 * exp (-2 * (δ / 2) ^ 2 * Fintype.card ι) + σ := by
  set c : ℝ := ((Fintype.card α : ℝ) - 1) * Nat.card W
  have hc0 : 0 ≤ c := mul_nonneg (by
    have : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
    have : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast this
    linarith) (Nat.cast_nonneg _)
  rcases hc0.lt_or_eq with hc | hc
  · have := level_bound hH W a hr0 hr1 hγ0 hγ1 hδ (div_nonneg hσ0 hc.le) hw₀ h₀ h₁
      (τ := σ / c) fun Z hZ => by
        rw [le_div_iff₀ hc, mul_comm]; exact hσ Z hZ
    refine this.trans (le_of_eq ?_)
    rw [show ((Fintype.card α : ℝ) - 1) * Nat.card W * (σ / c) = c * (σ / c) from rfl,
      mul_div_cancel₀ _ hc.ne']
  · have := level_bound hH W a hr0 hr1 hγ0 hγ1 hδ zero_le_one hw₀ h₀ h₁ (τ := 1)
      fun Z _ => by
        refine (isLaw_bern hγ0 hγ1).sum_mul_le fun x _ => ?_
        split_ifs <;> norm_num
    refine this.trans ?_
    rw [show ((Fintype.card α : ℝ) - 1) * Nat.card W * 1 = c by ring, ← hc]
    linarith

/-- The error of decoders reading the effective channel from uniform preparations on translates
`C a + 𝒜`, written with the displacement `u ∈ 𝒜`, the mask `w` and the flips `e`. -/
theorem sum_prepJoint_chan {β : Type*} [Fintype β] (k : ℝ) (A : Finset (Word ι))
    (C : β → Word ι) (W : Submodule (ZMod 2) (Word ι)) (q : ℝ) (F : β → Word ι → ℝ) :
    ∑ a, ∑ x₀, (k * unifSet (A.image (C a + ·)) x₀) * ∑ y, chan W q x₀ y * F a y =
      k * ∑ a, ∑ u, unifSet A u * ∑ w, unifSub W w * ∑ e, bern q e * F a (C a + u + w + e) := by
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [unifSet_image_add, sum_chan_mul, mul_assoc]
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight (C a)) _ _ fun x₀ => by
    rw [Equiv.subRight_apply, show C a + (x₀ - C a) = x₀ by abel]

/-- Exchange of an average over codebooks with an average over another variable. -/
theorem sum_mul_sum_comm {β γ : Type*} [Fintype β] [Fintype γ] (P : β → ℝ) (μ : γ → ℝ)
    (g : β → γ → ℝ) : ∑ D, P D * ∑ u, μ u * g D u = ∑ u, μ u * ∑ D, P D * g D u := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun D _ => by ring

/-- The random coding average of the error, for uniform preparations on translates of `𝒜`
(`hA`: a mask plus a word of weight `l`), against the codebook law `P`, given a bound `B` for
every tuple, displacement in `𝒜` and mask in `W`. -/
theorem avg_prep_le {β κ : Type*} [Fintype β] [Fintype κ] {k : ℝ} (hk : 0 ≤ k)
    {A : Finset (Word ι)} (hA : A.Nonempty) (W : Submodule (ZMod 2) (Word ι)) (q : ℝ)
    (P : κ → ℝ) (C : κ → β → Word ι) (F : κ → β → Word ι → ℝ) {B : ℝ}
    (hB : ∀ a u w, u ∈ A → w ∈ W →
      ∑ D, P D * ∑ e, bern q e * F D a (C D a + u + w + e) ≤ B) :
    ∑ D, P D * ∑ a, ∑ x₀, (k * unifSet (A.image (C D a + ·)) x₀) *
        ∑ y, chan W q x₀ y * F D a y ≤ k * Fintype.card β * B := by
  simp_rw [sum_prepJoint_chan k A]
  have e1 : ∀ D, P D * (k * ∑ a, ∑ u, unifSet A u * ∑ w, unifSub W w * ∑ e, bern q e *
      F D a (C D a + u + w + e)) = k * ∑ a, P D * ∑ u, unifSet A u * ∑ w, unifSub W w *
      ∑ e, bern q e * F D a (C D a + u + w + e) := fun D => by
    rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun a _ => by ring
  simp_rw [e1]
  rw [← mul_sum, sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hk
  refine le_trans (sum_le_sum fun a _ => ?_) (le_of_eq (by
    rw [sum_const, card_univ, nsmul_eq_mul] : ∑ _a : β, B = Fintype.card β * B))
  rw [sum_mul_sum_comm]
  refine (isLaw_unifSet hA).sum_mul_le fun u hu => ?_
  have hu' : u ∈ A := by by_contra h; exact hu (by simp [unifSet, h])
  rw [sum_mul_sum_comm]
  refine (isLaw_unifSub W).sum_mul_le fun w hw => ?_
  have hw' : w ∈ W := by by_contra h; exact hw (by simp [unifSub, h])
  exact hB a u w hu' hw'

theorem card_sub_le (W : Submodule (ZMod 2) (Word ι)) {κ : ℝ}
    (hW : (Module.finrank (ZMod 2) W : ℝ) ≤ κ * Fintype.card ι) :
    (Nat.card W : ℝ) ≤ (2 : ℝ) ^ (κ * Fintype.card ι) := by
  classical
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hW

end Common

section One

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The decoder at a single deadline**: the unique codeword accepted below the root `0` (the
parent of the top level), and `0` if there is none or more than one. -/
def dec1 (W : Submodule (ZMod 2) (Word ι)) (δ a₀ a₁ : ℝ) {m : ℕ} (D : Fin (m + 1) → Word ι)
    (y : Word ι) : Fin (m + 1) :=
  (pick fun b => Accepts W δ a₀ a₁ y 0 (D b)).getD 0

theorem ind_getD_le {α : Type*} [DecidableEq α] (o : Option α) (d a : α) :
    (if o.getD d = a then 0 else 1 : ℝ) ≤ if o = some a then 0 else 1 := by
  by_cases h : o = some a
  · rw [h, ite_eq_left rfl, Option.getD_some, ite_eq_left rfl]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- The mean weight of `s ⊕ n` against the target `N (q * β)` with `wt s = ⌊N β⌋`. -/
theorem mean_sub_bconv (N l : ℕ) (q β : ℝ) :
    mean N l q - N * bconv q β = ((l : ℝ) - N * β) * (1 - 2 * q) := by
  unfold mean bconv; ring

theorem abs_mean_sub_bconv_le {N l : ℕ} {q β δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hl : |(l : ℝ) - N * β| ≤ 1) (hδ : 2 ≤ δ * N) :
    |mean N l q - N * bconv q β| ≤ δ * N / 2 := by
  rw [mean_sub_bconv, abs_mul]
  have := abs_one_sub_two_mul_le hq0 hq1
  have h0 : 0 ≤ |(l : ℝ) - N * β| := abs_nonneg _
  nlinarith

theorem mean_half (N l : ℕ) : mean N l (1 / 2) = N * (1 / 2) := by unfold mean; ring

theorem bconv_half_left (x : ℝ) : bconv (1 / 2) x = 1 / 2 := by unfold bconv; ring

/-- **Attainability for one deadline** (Theorem 1, effective channel): random coding with uniform
codewords and preparations uniform on translates of `𝒜 = W + 𝒮`. -/
theorem code_one (hS : SphereLB) (hB : BallUB) (hH : HoeffdingWt) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2) (Δ : ℕ) {β₀ r ξ : ℝ} (hβ0 : 0 ≤ β₀) (hβ1 : β₀ ≤ 1 / 2) (hr : 0 ≤ r)
    (hξ : 0 < ξ) (hslack : r + ξ ≤ 1 - binEntBits (bconv (ptime p Δ) β₀)) :
    ∃ κ > 0, ∀ ε > 0, ∃ N₀ : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      N₀ ≤ Fintype.card ι → ∀ W : Submodule (ZMod 2) (Word ι),
      (Module.finrank (ZMod 2) W : ℝ) ≤ κ * Fintype.card ι →
      ∃ M : ℕ, 1 ≤ M ∧ r * Fintype.card ι ≤ logb 2 M ∧
      ∃ (c : ℕ) (prep : Msg [(M, Δ)] → Finset (Word ι)) (ds : WDecs ι [(M, Δ)]),
        0 < c ∧ (∀ a, #(prep a) = c) ∧
        Fintype.card ι * (binEntBits β₀ - ξ) ≤ logb 2 c ∧
        ∀ e ∈ effErrs W p [(M, Δ)] 0 (prepJoint prep) ds, e ≤ ε := by
  -- the parameters of the test
  set q := ptime p Δ with hq_def
  have hqm := ptime_mem hp0.le (by linarith) Δ
  have hq : q < 1 / 2 := by
    have : 0 < (1 - 2 * p) ^ Δ := pow_pos (by linarith) Δ
    simp only [q, ptime]; linarith
  have hβ : β₀ < 1 / 2 := by
    rcases hβ1.lt_or_eq with h | h
    · exact h
    · exfalso
      have : bconv q β₀ = 1 / 2 := by rw [h]; unfold bconv; ring
      rw [this, binEntBits_half] at hslack; linarith
  set a₀ := bconv q β₀ with ha₀_def
  have ha₀ : a₀ < 1 / 2 := by
    have : 0 < (1 - 2 * q) * (1 - 2 * β₀) := mul_pos (by linarith) (by linarith)
    rw [ha₀_def, bconv_eq]; linarith
  have ha₀0 : 0 ≤ a₀ := (bconv_mem hqm ⟨hβ0, by linarith⟩).1
  have hslack' : r + ξ ≤ binEntBits (1 / 2) - binEntBits a₀ := by
    rw [binEntBits_half]; exact hslack
  -- the tolerance `δ`, and the continuity of `h` at `β₀`
  obtain ⟨δ, ⟨hδa, hδc₀, hδc₁⟩, hδ0⟩ :=
    ((eventually_delta (a₁ := 1 / 2) ha₀ (η := ξ / 8) (by positivity)).and
      self_mem_nhdsWithin).exists
  have hδpos : (0 : ℝ) < δ := hδ0
  obtain ⟨d, hd, hcont⟩ :=
    Metric.continuous_iff.1 binEntBits_continuous β₀ (ξ / 2) (by positivity)
  refine ⟨ξ / 4, by positivity, fun ε hε => ?_⟩
  -- the size `N₀`
  have hlim : Tendsto (fun N : ℕ => 4 * exp (-(2 * (δ / 2) ^ 2) * N) +
      ((N : ℝ) + 1) * (2 : ℝ) ^ (-(ξ / 2 * N))) atTop (𝓝 0) := by
    have h1 := (tendsto_exp_neg_mul (c := 2 * (δ / 2) ^ 2) (by positivity)).const_mul 4
    have h2 := tendsto_succ_mul_two_rpow (c := ξ / 2) (by positivity)
    simpa using h1.add h2
  have hlim2 := tendsto_succ_mul_two_rpow (c := ξ / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hlim.eventually_le_const hε).and
    ((hlim2.eventually_le_const one_pos).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (2 / δ) (2 / d))).and
        (eventually_ge_atTop 1))))
  refine ⟨N₀, fun ι _ _ hN W hW => ?_⟩
  obtain ⟨hE, hE2, hNbig, hN1⟩ := hN₀ _ hN
  set N := Fintype.card ι with hN_def
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hδN : 2 ≤ δ * N := by
    have := (le_max_left _ _).trans hNbig
    rw [div_le_iff₀ hδpos] at this; linarith
  have hdN : 2 / d ≤ N := (le_max_right _ _).trans hNbig
  -- the number of words
  set m := ⌊(2 : ℝ) ^ (r * N)⌋₊
  have hm : (m : ℝ) ≤ (2 : ℝ) ^ (r * N) := Nat.floor_le (by positivity)
  have hM : r * N ≤ logb 2 ((m + 1 : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  -- the prepared set `𝒜 = W + 𝒮`
  set l₀ := ⌊(N : ℝ) * β₀⌋₊
  have hl₀a : (l₀ : ℝ) ≤ N * β₀ := Nat.floor_le (by positivity)
  have hl₀b : (N : ℝ) * β₀ < l₀ + 1 := Nat.lt_floor_add_one _
  have hl₀N : l₀ ≤ N := by
    have : (l₀ : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hl₀ : |(l₀ : ℝ) - N * β₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set A := prepSet W l₀
  have hA := prepSet_nonempty W hl₀N
  have hWc := card_sub_le W hW
  -- the random codebook and its average error
  set P : (Fin (m + 1) → Word ι) → ℝ := fun D => ∏ b, bern (1 / 2) (D b)
  have hP : IsLaw P := isLaw_pi (isLaw_bern (by norm_num) (by norm_num))
  set σ : ℝ := ((N : ℝ) + 1) * (2 : ℝ) ^ (-(ξ / 2 * N))
  have hσ0 : 0 ≤ σ := by positivity
  set g : (Fin (m + 1) → Word ι) → ℝ := fun D =>
    (effErrs W p [(m + 1, Δ)] 0 (prepJoint fun a => A.image (D a.1 + ·))
      (.cons (dec1 W δ a₀ (1 / 2) D) .nil)).sum
  have hg : ∑ D, P D * g D ≤ ε := by
    simp only [g, effErrs, List.sum_cons, List.sum_nil, add_zero, prepJoint, zero_add]
    have hk : ((Fintype.card (Msg [(m + 1, Δ)]) : ℝ))⁻¹ *
        Fintype.card (Fin (m + 1) × Msg []) = 1 := by
      rw [card_msg_cons, Fintype.card_prod, Fintype.card_fin]
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * Fintype.card (Msg []) := by
        have : 0 < Fintype.card (Msg []) := Fintype.card_pos_iff.2 ⟨()⟩
        positivity
      have h1 : (0 : ℝ) < Fintype.card (Msg []) := by
        exact_mod_cast Fintype.card_pos_iff.2 ⟨()⟩
      push_cast
      field_simp
    refine (avg_prep_le (β := Fin (m + 1) × Msg [])
      (k := ((Fintype.card (Msg [(m + 1, Δ)]) : ℝ))⁻¹) (by positivity) hA W q P
      (fun D a => D a.1)
      (fun D a y => if dec1 W δ a₀ (1 / 2) D y = a.1 then 0 else 1)
      (B := 4 * exp (-(2 * (δ / 2) ^ 2) * N) + σ) ?_).trans ?_
    · intro a u w hu hw
      obtain ⟨w₀, hw₀, s, hs, rfl⟩ := mem_prepSet hu
      have heq : ∀ (D : Fin (m + 1) → Word ι) (e : Word ι),
          D a.1 + (w₀ + s) + w + e = D a.1 + ((w₀ + w) + s) + e := fun D e => by abel
      calc ∑ D, P D * ∑ e, bern q e *
            (if dec1 W δ a₀ (1 / 2) D (D a.1 + (w₀ + s) + w + e) = a.1 then (0 : ℝ) else 1)
          ≤ ∑ D, P D * ∑ e, bern q e *
            (if pick (fun b => Accepts W δ a₀ (1 / 2) (D a.1 + ((w₀ + w) + s) + e) 0 (D b)) =
              some a.1 then (0 : ℝ) else 1) := by
            refine sum_mul_le_sum_mul hP.1 fun D => sum_mul_le_sum_mul
              (bern_nonneg hqm.1 hqm.2) fun e => ?_
            rw [heq]
            exact ind_getD_le _ _ _
        _ ≤ 4 * exp (-2 * (δ / 2) ^ 2 * N) + σ := by
            refine level_bound' hH W a.1 hqm.1 hqm.2 (by norm_num) (by norm_num) hδpos.le hσ0
              (W.add_mem hw₀ hw) ?_ ?_ fun Z hZ => ?_
            · rw [hs]; exact abs_mean_sub_bconv_le hqm.1 hqm.2 hl₀ hδN
            · rw [bconv_half_left, mean_half, sub_self, abs_zero]; positivity
            · rw [Fintype.card_fin]
              push_cast
              rw [add_sub_cancel_right]
              exact sib_le hS hB W (by norm_num) (by norm_num) ha₀0 hδpos.le hδa hδc₀ hδc₁
                hslack' hm hWc hN1 Z hZ
        _ = 4 * exp (-(2 * (δ / 2) ^ 2) * N) + σ := by ring_nf
    · rw [hk, one_mul]; exact hE
  obtain ⟨D, hD⟩ := hP.exists_le hg
  refine ⟨m + 1, by omega, hM, #A, fun a => A.image (D a.1 + ·),
    .cons (dec1 W δ a₀ (1 / 2) D) .nil, card_pos.2 hA, fun a => card_image_add A _, ?_, ?_⟩
  · -- the preparation cost, eq. (shell)
    have hx : binEntBits β₀ - ξ / 2 ≤ binEntBits ((l₀ : ℝ) / N) := by
      have hdist : dist ((l₀ : ℝ) / N) β₀ < d := by
        rw [Real.dist_eq, show (l₀ : ℝ) / N - β₀ = ((l₀ : ℝ) - N * β₀) / N by field_simp,
          abs_div, abs_of_pos hNr, div_lt_iff₀ hNr]
        have : 2 ≤ d * N := by rw [div_le_iff₀ hd] at hdN; linarith
        linarith
      have := hcont _ hdist
      rw [Real.dist_eq] at this
      linarith [neg_abs_le (binEntBits ((l₀ : ℝ) / N) - binEntBits β₀)]
    have hN2 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) := by
      have h2 : (2 : ℝ) ^ (-(ξ / 2 * N)) * (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) = 1 := by
        rw [← Real.rpow_add (by norm_num), show -(ξ / 2 * N) + N * (ξ / 2) = 0 by ring,
          Real.rpow_zero]
      calc (N : ℝ) + 1 = ((N : ℝ) + 1) * (2 : ℝ) ^ (-(ξ / 2 * N)) *
            (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) := by rw [mul_assoc, h2, mul_one]
        _ ≤ 1 * (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) :=
            mul_le_mul_of_nonneg_right hE2 (by positivity)
        _ = (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) := one_mul _
    have h1 := logb_choose_ge hS hl₀N hx hN2 hN1
    have hC : (0 : ℝ) < N.choose l₀ := by exact_mod_cast Nat.choose_pos hl₀N
    have h2 : logb 2 (N.choose l₀ : ℝ) ≤ logb 2 (#A : ℝ) := by
      rw [Real.logb_le_logb (by norm_num) hC (by exact_mod_cast card_pos.2 hA)]
      exact_mod_cast choose_le_card_prepSet W l₀
    calc (N : ℝ) * (binEntBits β₀ - ξ) = N * (binEntBits β₀ - ξ / 2 - ξ / 2) := by ring
      _ ≤ logb 2 (#A : ℝ) := h1.trans h2
  · intro e he
    simp only [effErrs, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [he]
    simpa [g, effErrs] using hD

end One

end Irrev.Bridge.Ach
