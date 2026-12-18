import IrrevBridgeAchCodeLevel

/-! # The exponents of the coding argument

Section "Packing with a common mask in both tests" and eq. (shell) of the bridge paper, with the
sphere and ball estimates `SphereLB`, `BallUB` as hypotheses.

* `sum_bern_near_le`: a child drawn with i.i.d. coordinates lands within `a₀ ± δ` of a fixed
  word `Z` with probability at most `(N + 1) 2^{N h(a₀ + δ)} / 2^{N h(wt Z / N)}` (averaging over
  the sphere of `Z`, then the ball and sphere estimates), for `a₀ + δ ≤ 1/2`;
* `sib_le`: with at most `2^{rN}` siblings, at most `2^{ξN/4}` trial masks, the slack
  `r + ξ ≤ h(a₁) - h(a₀)` and `δ` small for the continuity of `h`, the union bound over the
  siblings and the masks is at most `(N + 1) 2^{-ξN/2}`;
* `eventually_delta`: such a `δ` exists for every pair `a₀ < 1/2`, `a₁`;
* `prepSet W l = W + S_l` (`S_l` the Hamming sphere of radius `l`): every word of it is a mask plus
  a word of weight `l`, and it has at least `C(N, l)` words (`logb_choose_ge`: eq. (shell));
* limits: `(N + 1) 2^{-cN} → 0`, `exp(-cN) → 0`.
-/

noncomputable section

namespace Irrev.Bridge.Ach

open Finset Real Irrev.Cap.Upper Filter Topology

open scoped Pointwise

/-! ## Binary entropy -/

theorem binEntBits_monotoneOn : MonotoneOn binEntBits (Set.Icc 0 (1 / 2)) :=
  binEntBits_strictMonoOn.monotoneOn

/-- For every pair `a₀ < 1/2`, `a₁` and `η > 0`, all small `δ > 0` satisfy `a₀ + δ ≤ 1/2`,
`h(a₀ + δ) ≤ h(a₀) + η` and `h(t) ≥ h(a₁) - η` for `|t - a₁| ≤ δ`. -/
theorem eventually_delta {a₀ a₁ η : ℝ} (ha₀ : a₀ < 1 / 2) (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), a₀ + δ ≤ 1 / 2 ∧ binEntBits (a₀ + δ) ≤ binEntBits a₀ + η ∧
      ∀ t, |t - a₁| ≤ δ → binEntBits a₁ - η ≤ binEntBits t := by
  obtain ⟨d₀, hd₀, h₀⟩ := Metric.continuous_iff.1 binEntBits_continuous a₀ η hη
  obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuous_iff.1 binEntBits_continuous a₁ η hη
  have hpos : (0 : ℝ) < min (min d₀ d₁) (1 / 2 - a₀) := lt_min (lt_min hd₀ hd₁) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hδd₀ : δ < d₀ := hδ1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδd₁ : δ < d₁ := hδ1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδa : δ < 1 / 2 - a₀ := hδ1.trans_le (min_le_right _ _)
  refine ⟨by linarith, ?_, fun t ht => ?_⟩
  · have := h₀ (a₀ + δ) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]; exact hδd₀)
    rw [Real.dist_eq] at this
    linarith [le_abs_self (binEntBits (a₀ + δ) - binEntBits a₀)]
  · have := h₁ t (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this
    linarith [neg_abs_le (binEntBits t - binEntBits a₁)]

/-! ## Limits -/

theorem tendsto_succ_mul_two_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (2 : ℝ) ^ (-(c * N))) atTop (𝓝 0) := by
  set ρ : ℝ := (2 : ℝ) ^ (-c)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have e : ∀ N : ℕ, ((N : ℝ) + 1) * (2 : ℝ) ^ (-(c * N)) = (N : ℝ) ^ 1 * ρ ^ N + ρ ^ N := by
    intro N
    rw [show -(c * N) = -c * N by ring, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    ring
  simp_rw [e]
  simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (by rw [abs_of_nonneg hρ0]; exact hρ1)).add (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)

theorem tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => Real.exp (-c * N)) atTop (𝓝 0) := by
  have e : ∀ N : ℕ, Real.exp (-c * N) = Real.exp (-c) ^ N := fun N => by
    rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [e]
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le ?_
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)

/-! ## The sibling estimate -/

section Sib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Packing estimate for one sibling.** -/
theorem sum_bern_near_le (hS : SphereLB) (hB : BallUB) {γ δ a₀ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (ha₀ : 0 ≤ a₀) (hδ : 0 ≤ δ) (had : a₀ + δ ≤ 1 / 2)
    (hN : 0 < Fintype.card ι) (Z : Word ι) :
    ∑ x, bern γ x *
        (if |(wt (Z - x) : ℝ) - Fintype.card ι * a₀| ≤ δ * Fintype.card ι then 1 else 0) ≤
      ((Fintype.card ι : ℝ) + 1) * (2 : ℝ) ^ ((Fintype.card ι : ℝ) * binEntBits (a₀ + δ)) /
        (2 : ℝ) ^ ((Fintype.card ι : ℝ) * binEntBits ((wt Z : ℝ) / Fintype.card ι)) := by
  set N := Fintype.card ι
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set R : ℕ := ⌊(N : ℝ) * (a₀ + δ)⌋₊
  have hR : (R : ℝ) ≤ N * (a₀ + δ) := Nat.floor_le (by positivity)
  -- the event is inside the ball of radius `R`
  have hle : ∑ x, bern γ x *
      (if |(wt (Z - x) : ℝ) - N * a₀| ≤ δ * N then 1 else 0) ≤
      ∑ x, bern γ x * (if wt (Z - x) ≤ R then 1 else 0) := by
    refine sum_mul_le_sum_mul (bern_nonneg hγ0 hγ1) fun x => ?_
    by_cases h : |(wt (Z - x) : ℝ) - N * a₀| ≤ δ * N
    · rw [ite_eq_left h, ite_eq_left]
      refine Nat.le_floor ?_
      have := (abs_le.1 h).2
      nlinarith
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  -- ball and sphere estimates
  have hball : (#{t : Word ι | wt t ≤ R} : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * binEntBits (a₀ + δ)) := by
    rw [card_wt_le]
    push_cast
    have h2R : 2 * R ≤ N := by
      have : (2 * R : ℝ) ≤ N := by nlinarith
      exact_mod_cast this
    refine (hB N R h2R).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine mul_le_mul_of_nonneg_left ?_ hNr.le
    refine binEntBits_monotoneOn ⟨by positivity, ?_⟩ ⟨by linarith, had⟩ ?_
    · rw [div_le_iff₀ hNr]; nlinarith
    · rw [div_le_iff₀ hNr]; linarith
  have hsph := hS N (wt Z) (wt_le_card Z)
  have hC : (0 : ℝ) < N.choose (wt Z) := by exact_mod_cast Nat.choose_pos (wt_le_card Z)
  have havg := choose_mul_sum_bern_le hγ0 hγ1 Z R
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) * binEntBits ((wt Z : ℝ) / N)) := by positivity
  refine hle.trans ?_
  rw [le_div_iff₀ hpow]
  have hP : 0 ≤ ∑ x, bern γ x * (if wt (Z - x) ≤ R then (1 : ℝ) else 0) :=
    sum_nonneg fun x _ => mul_nonneg (bern_nonneg hγ0 hγ1 x) (by split_ifs <;> norm_num)
  calc (∑ x, bern γ x * (if wt (Z - x) ≤ R then (1 : ℝ) else 0)) *
        (2 : ℝ) ^ ((N : ℝ) * binEntBits ((wt Z : ℝ) / N))
      ≤ (∑ x, bern γ x * (if wt (Z - x) ≤ R then (1 : ℝ) else 0)) *
          ((N + 1) * N.choose (wt Z)) := mul_le_mul_of_nonneg_left hsph hP
    _ = (N + 1) * ((N.choose (wt Z) : ℝ) *
          ∑ x, bern γ x * (if wt (Z - x) ≤ R then (1 : ℝ) else 0)) := by ring
    _ ≤ (N + 1) * (2 : ℝ) ^ ((N : ℝ) * binEntBits (a₀ + δ)) :=
        mul_le_mul_of_nonneg_left (havg.trans hball) (by positivity)

/-- **The union bound over siblings and trial masks** for one test, under the slack. -/
theorem sib_le (hS : SphereLB) (hB : BallUB) (W : Submodule (ZMod 2) (Word ι)) {γ δ a₀ a₁ ξ r : ℝ}
    {m : ℕ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha₀ : 0 ≤ a₀) (hδ : 0 ≤ δ) (had : a₀ + δ ≤ 1 / 2)
    (hc₀ : binEntBits (a₀ + δ) ≤ binEntBits a₀ + ξ / 8)
    (hc₁ : ∀ t, |t - a₁| ≤ δ → binEntBits a₁ - ξ / 8 ≤ binEntBits t)
    (hslack : r + ξ ≤ binEntBits a₁ - binEntBits a₀)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ (r * Fintype.card ι))
    (hW : (Nat.card W : ℝ) ≤ (2 : ℝ) ^ (ξ / 4 * Fintype.card ι))
    (hN : 0 < Fintype.card ι) (Z : Word ι)
    (hZ : |(wt Z : ℝ) - Fintype.card ι * a₁| ≤ δ * Fintype.card ι) :
    (m : ℝ) * Nat.card W * ∑ x, bern γ x *
        (if |(wt (Z - x) : ℝ) - Fintype.card ι * a₀| ≤ δ * Fintype.card ι then 1 else 0) ≤
      ((Fintype.card ι : ℝ) + 1) * (2 : ℝ) ^ (-(ξ / 2 * Fintype.card ι)) := by
  set N := Fintype.card ι
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum := sum_bern_near_le hS hB hγ0 hγ1 ha₀ hδ had hN Z
  have hZ' : |(wt Z : ℝ) / N - a₁| ≤ δ := by
    rw [show (wt Z : ℝ) / N - a₁ = ((wt Z : ℝ) - N * a₁) / N by field_simp, abs_div,
      abs_of_pos hNr, div_le_iff₀ hNr]
    linarith
  have hhZ := hc₁ _ hZ'
  have hpowZ : (2 : ℝ) ^ ((N : ℝ) * (binEntBits a₁ - ξ / 8)) ≤
      (2 : ℝ) ^ ((N : ℝ) * binEntBits ((wt Z : ℝ) / N)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hhZ hNr.le)
  have hpow0 : (2 : ℝ) ^ ((N : ℝ) * binEntBits (a₀ + δ)) ≤
      (2 : ℝ) ^ ((N : ℝ) * (binEntBits a₀ + ξ / 8)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hc₀ hNr.le)
  have hP : 0 ≤ ∑ x, bern γ x *
      (if |(wt (Z - x) : ℝ) - N * a₀| ≤ δ * N then (1 : ℝ) else 0) :=
    sum_nonneg fun x _ => mul_nonneg (bern_nonneg hγ0 hγ1 x) (by split_ifs <;> norm_num)
  have hsum' : ∑ x, bern γ x *
      (if |(wt (Z - x) : ℝ) - N * a₀| ≤ δ * N then (1 : ℝ) else 0) ≤
      (N + 1) * (2 : ℝ) ^ ((N : ℝ) * (binEntBits a₀ + ξ / 8)) /
        (2 : ℝ) ^ ((N : ℝ) * (binEntBits a₁ - ξ / 8)) := by
    refine hsum.trans ?_
    gcongr
  have hmW : (m : ℝ) * Nat.card W ≤ (2 : ℝ) ^ (r * N) * (2 : ℝ) ^ (ξ / 4 * N) :=
    mul_le_mul hm hW (by positivity) (by positivity)
  calc (m : ℝ) * Nat.card W * ∑ x, bern γ x *
        (if |(wt (Z - x) : ℝ) - N * a₀| ≤ δ * N then (1 : ℝ) else 0)
      ≤ (2 : ℝ) ^ (r * N) * (2 : ℝ) ^ (ξ / 4 * N) *
          ((N + 1) * (2 : ℝ) ^ ((N : ℝ) * (binEntBits a₀ + ξ / 8)) /
            (2 : ℝ) ^ ((N : ℝ) * (binEntBits a₁ - ξ / 8))) :=
        mul_le_mul hmW hsum' hP (by positivity)
    _ = (N + 1) * (2 : ℝ) ^ (r * N + ξ / 4 * N + N * (binEntBits a₀ + ξ / 8) -
          N * (binEntBits a₁ - ξ / 8)) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num),
          Real.rpow_add (by norm_num)]
        ring
    _ ≤ (N + 1) * (2 : ℝ) ^ (-(ξ / 2 * N)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          (by positivity)
        nlinarith

end Sib

/-! ## The prepared sets: eq. (shell) -/

section Prep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamming sphere of radius `l`. -/
def sphere (l : ℕ) : Finset (Word ι) := univ.filter fun x => wt x = l

/-- `𝒜 = W + 𝒮`, the union of the cosets of `W` through the sphere of radius `l`. -/
def prepSet (W : Submodule (ZMod 2) (Word ι)) (l : ℕ) : Finset (Word ι) :=
  open Classical in univ.filter (· ∈ W) + sphere l

theorem mem_prepSet {W : Submodule (ZMod 2) (Word ι)} {l : ℕ} {u : Word ι}
    (hu : u ∈ prepSet W l) : ∃ w₀ ∈ W, ∃ s : Word ι, wt s = l ∧ u = w₀ + s := by
  classical
  unfold prepSet at hu
  obtain ⟨w₀, hw₀, s, hs, rfl⟩ := Finset.mem_add.1 hu
  exact ⟨w₀, (Finset.mem_filter.1 hw₀).2, s, (Finset.mem_filter.1 hs).2, rfl⟩

theorem choose_le_card_prepSet (W : Submodule (ZMod 2) (Word ι)) (l : ℕ) :
    (Fintype.card ι).choose l ≤ #(prepSet W l) := by
  classical
  rw [← card_wt_eq l]
  refine card_le_card fun x hx => ?_
  unfold prepSet
  exact Finset.mem_add.2 ⟨0, Finset.mem_filter.2 ⟨mem_univ _, W.zero_mem⟩, x, hx, zero_add x⟩

theorem prepSet_nonempty (W : Submodule (ZMod 2) (Word ι)) {l : ℕ} (hl : l ≤ Fintype.card ι) :
    (prepSet W l).Nonempty := by
  rw [← card_pos]
  exact (Nat.choose_pos hl).trans_le (choose_le_card_prepSet W l)

end Prep

/-- **Eq. (shell)**: `logb₂ C(N, l) ≥ N (x - y)` when `h(l/N) ≥ x` and `N + 1 ≤ 2^{N y}`. -/
theorem logb_choose_ge (hS : SphereLB) {N l : ℕ} (hl : l ≤ N) {x y : ℝ}
    (hx : x ≤ binEntBits ((l : ℝ) / N)) (hN : (N : ℝ) + 1 ≤ (2 : ℝ) ^ ((N : ℝ) * y)) (hN0 : 0 < N) :
    (N : ℝ) * (x - y) ≤ logb 2 (N.choose l) := by
  have hC : (0 : ℝ) < N.choose l := by exact_mod_cast Nat.choose_pos hl
  have hsph := hS N l hl
  rw [Real.le_logb_iff_rpow_le (by norm_num) hC]
  have h1 : (2 : ℝ) ^ ((N : ℝ) * (x - y)) * (2 : ℝ) ^ ((N : ℝ) * y) =
      (2 : ℝ) ^ ((N : ℝ) * x) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have h2 : (2 : ℝ) ^ ((N : ℝ) * x) ≤ (2 : ℝ) ^ ((N : ℝ) * binEntBits ((l : ℝ) / N)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hx (by positivity))
  have key : (2 : ℝ) ^ ((N : ℝ) * (x - y)) * (2 : ℝ) ^ ((N : ℝ) * y) ≤
      (N.choose l : ℝ) * (2 : ℝ) ^ ((N : ℝ) * y) := by
    rw [h1]
    calc (2 : ℝ) ^ ((N : ℝ) * x) ≤ (2 : ℝ) ^ ((N : ℝ) * binEntBits ((l : ℝ) / N)) := h2
      _ ≤ ((N : ℝ) + 1) * N.choose l := hsph
      _ ≤ (2 : ℝ) ^ ((N : ℝ) * y) * N.choose l := mul_le_mul_of_nonneg_right hN hC.le
      _ = (N.choose l : ℝ) * (2 : ℝ) ^ ((N : ℝ) * y) := mul_comm _ _
  exact le_of_mul_le_mul_right key (by positivity)

end Irrev.Bridge.Ach
