import IrrevCapUpperConst

/-! # Binary entropy, its inverse and the one-step curve of a binary noise layer

Section "The entropy curve for a binary noise layer" of the bridge paper ("The cost of hidden
memory on graphs") and the notation of eq. (function). Entropy is in bits: `h = binEntBits`
(`Real.binEntropy / log 2`, shared with the capacity upper bounds).

* `hInv`: the inverse `h⁻¹ : [0,1] → [0,1/2]` of `h` on `[0,1/2]`, extended constantly outside
  `[0,1]` (`hInv y = 0` for `y ≤ 0`, `hInv y = 1/2` for `y ≥ 1`). `binEntBits_hInv`,
  `hInv_binEntBits`, `hInv_mono`.
* `bconv x y = x * y = x(1-y) + (1-x)y`, `ptime p t = p_t = (1 - r^t)/2` with `r = 1 - 2p`, and
  `bconv_ptime`: `p_s * p_t = p_{s+t}`.
* `gBias z = g(z) = 1 - h((1-z)/2)`, the deficit of a bit with bias `z`; it is even, maps
  `[-1,1]` onto `[0,1]` and is strictly increasing on `[0,1]`. `gInv` is its inverse on `[0,1]`.
* `gerberPhi q d = 1 - h(q * h⁻¹(1-d))`, the deficit after one flip of rate `q` of a bit with
  deficit `d`. With `r = 1 - 2q`, `gerberPhi_gBias`: `φ(g(z)) = g(rz)` (the paper's definition
  of `φ`), and `gerberPhi_binEntBits`: the single-bit fact `φ(1 - h(x)) = 1 - h(q * x)`.

The analytic properties of `φ` (concavity, `r²`-Lipschitz) are in `IrrevBridgeGerberPhi`.
-/

noncomputable section

namespace Irrev.Bridge

open Real Set Irrev.Cap.Upper

/-! ## Binary entropy in bits -/

theorem binEntBits_zero : binEntBits 0 = 0 := by simp [binEntBits]

theorem binEntBits_one : binEntBits 1 = 0 := by simp [binEntBits]

theorem binEntBits_half : binEntBits (1 / 2) = 1 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold binEntBits
  rw [one_div, Real.binEntropy_two_inv, div_self hl]

theorem binEntBits_one_sub (x : ℝ) : binEntBits (1 - x) = binEntBits x := by
  simp [binEntBits]

theorem binEntBits_continuous : Continuous binEntBits :=
  Real.binEntropy_continuous.div_const _

theorem binEntBits_strictMonoOn : StrictMonoOn binEntBits (Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.binEntropy_strictMonoOn (by simpa [one_div] using ha) (by simpa [one_div] using hb)
    hab
  exact div_lt_div_of_pos_right h hl

theorem binEntBits_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEntBits x :=
  div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_pos (by norm_num)).le

theorem binEntBits_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : binEntBits x ∈ Icc (0 : ℝ) 1 :=
  ⟨binEntBits_nonneg h0 h1, binEntBits_le_one x⟩

theorem binEntBits_lt_one {x : ℝ} (hx : x ≠ 1 / 2) : binEntBits x < 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binEntBits
  rw [div_lt_one hl, Real.binEntropy_lt_log_two]
  simpa [one_div] using hx

/-! ## The inverse `h⁻¹ : [0,1] → [0,1/2]` -/

/-- The clamp of `y` to `[0,1]`. -/
def clamp01 (y : ℝ) : ℝ := max 0 (min y 1)

theorem clamp01_mem (y : ℝ) : clamp01 y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp01_of_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : clamp01 y = y := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]

theorem clamp01_mono : Monotone clamp01 := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem clamp01_one_sub (y : ℝ) : clamp01 (1 - y) = 1 - clamp01 y := by
  unfold clamp01
  rcases le_total y 0 with h | h
  · rw [min_eq_right (by linarith), max_eq_right zero_le_one, min_eq_left (by linarith),
      max_eq_left h]; ring
  rcases le_total y 1 with h' | h'
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left h', max_eq_right h]
  · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_right h',
      max_eq_right zero_le_one]; ring

theorem clamp01_sub_le {a b : ℝ} (hab : a ≤ b) : clamp01 b - clamp01 a ≤ b - a := by
  unfold clamp01
  rcases le_total b 0 with hb | hb
  · rw [max_eq_left (min_le_of_left_le hb), max_eq_left (min_le_of_left_le (hab.trans hb))]
    linarith
  rcases le_total a 1 with ha | ha
  · rw [max_eq_right (le_min hb zero_le_one)]
    rcases le_total a 0 with ha0 | ha0
    · rw [max_eq_left (min_le_of_left_le ha0)]
      linarith [min_le_left b 1]
    · rw [max_eq_right (le_min ha0 zero_le_one), min_eq_left ha]
      linarith [min_le_left b 1]
  · rw [min_eq_right ha, min_eq_right (ha.trans hab)]; linarith

theorem exists_binEntBits_eq {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ∃ x ∈ Icc (0 : ℝ) (1 / 2), binEntBits x = y := by
  have := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    binEntBits_continuous.continuousOn
  rw [binEntBits_zero, binEntBits_half] at this
  exact this ⟨h0, h1⟩

/-- `h⁻¹ : [0,1] → [0,1/2]`, the inverse of `h` on `[0, 1/2]`, extended constantly outside
`[0,1]`. -/
def hInv (y : ℝ) : ℝ := Function.invFunOn binEntBits (Icc 0 (1 / 2)) (clamp01 y)

theorem hInv_mem (y : ℝ) : hInv y ∈ Icc (0 : ℝ) (1 / 2) :=
  Function.invFunOn_mem (exists_binEntBits_eq (clamp01_mem y).1 (clamp01_mem y).2)

theorem binEntBits_hInv (y : ℝ) : binEntBits (hInv y) = clamp01 y :=
  Function.invFunOn_eq (exists_binEntBits_eq (clamp01_mem y).1 (clamp01_mem y).2)

theorem binEntBits_hInv_of_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : binEntBits (hInv y) = y := by
  rw [binEntBits_hInv, clamp01_of_mem h0 h1]

theorem hInv_binEntBits {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : hInv (binEntBits x) = x := by
  have hm := binEntBits_mem hx.1 (by linarith [hx.2])
  exact binEntBits_strictMonoOn.injOn (hInv_mem _) hx (binEntBits_hInv_of_mem hm.1 hm.2)

/-- `h⁻¹(h(x)) = min(x, 1-x)` on `[0,1]`. -/
theorem hInv_binEntBits' {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    hInv (binEntBits x) = min x (1 - x) := by
  rcases le_total x (1 / 2) with h | h
  · rw [min_eq_left (by linarith), hInv_binEntBits ⟨h0, h⟩]
  · rw [min_eq_right (by linarith), ← binEntBits_one_sub,
      hInv_binEntBits ⟨by linarith, by linarith⟩]

theorem hInv_mono : Monotone hInv := fun a b hab =>
  (binEntBits_strictMonoOn.le_iff_le (hInv_mem a) (hInv_mem b)).1
    (by rw [binEntBits_hInv, binEntBits_hInv]; exact clamp01_mono hab)

theorem hInv_clamp01 (y : ℝ) : hInv (clamp01 y) = hInv y := by
  have h := clamp01_mem y
  unfold hInv; rw [clamp01_of_mem h.1 h.2]

theorem hInv_zero : hInv 0 = 0 := by
  simpa [binEntBits_zero] using hInv_binEntBits (x := 0) ⟨le_rfl, by norm_num⟩

theorem hInv_one : hInv 1 = 1 / 2 := by
  have h := hInv_binEntBits (x := 1 / 2) ⟨by norm_num, le_rfl⟩
  rwa [binEntBits_half] at h

/-! ## Binary convolution and the times `p_t` -/

/-- The binary convolution `x * y = x(1-y) + (1-x)y`. -/
def bconv (x y : ℝ) : ℝ := x * (1 - y) + (1 - x) * y

theorem bconv_eq (x y : ℝ) : bconv x y = (1 - (1 - 2 * x) * (1 - 2 * y)) / 2 := by
  unfold bconv; ring

theorem bconv_comm (x y : ℝ) : bconv x y = bconv y x := by unfold bconv; ring

theorem bconv_zero (x : ℝ) : bconv x 0 = x := by unfold bconv; ring

theorem bconv_one_sub (x y : ℝ) : bconv x (1 - y) = 1 - bconv x y := by unfold bconv; ring

theorem bconv_mem {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    bconv x y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy
  unfold bconv
  constructor <;> nlinarith [mul_nonneg hx0 hy0, mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1)]

/-- `p_t = (1 - r^t)/2` with `r = 1 - 2p`: the flip probability of `t` independent rate-`p`
flips. -/
def ptime (p : ℝ) (t : ℕ) : ℝ := (1 - (1 - 2 * p) ^ t) / 2

theorem one_sub_two_mul_ptime (p : ℝ) (t : ℕ) : 1 - 2 * ptime p t = (1 - 2 * p) ^ t := by
  unfold ptime; ring

theorem ptime_zero (p : ℝ) : ptime p 0 = 0 := by simp [ptime]

theorem ptime_one (p : ℝ) : ptime p 1 = p := by simp [ptime]

/-- The convolution identity `p_s * p_t = p_{s+t}`. -/
theorem bconv_ptime (p : ℝ) (s t : ℕ) : bconv (ptime p s) (ptime p t) = ptime p (s + t) := by
  rw [bconv_eq, one_sub_two_mul_ptime, one_sub_two_mul_ptime, ptime, pow_add]

theorem abs_one_sub_two_mul_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : |1 - 2 * p| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

theorem ptime_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) : ptime p t ∈ Icc (0 : ℝ) 1 := by
  have h : |(1 - 2 * p) ^ t| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_one_sub_two_mul_le hp0 hp1)
  rw [abs_le] at h
  unfold ptime
  constructor <;> linarith [h.1, h.2]

/-! ## The deficit of a biased bit, `g(z) = 1 - h((1-z)/2)` -/

/-- `g(z) = 1 - h((1-z)/2)`: the deficit `1 - H` of a bit with bias `z = 1 - 2 Pr[1]`. -/
def gBias (z : ℝ) : ℝ := 1 - binEntBits ((1 - z) / 2)

theorem gBias_neg (z : ℝ) : gBias (-z) = gBias z := by
  unfold gBias
  rw [← binEntBits_one_sub ((1 - z) / 2)]
  congr 2; ring

theorem gBias_abs (z : ℝ) : gBias |z| = gBias z := by
  rcases abs_choice z with h | h <;> rw [h]
  exact gBias_neg z

theorem gBias_zero : gBias 0 = 0 := by
  unfold gBias; norm_num [binEntBits_half]

theorem gBias_one : gBias 1 = 1 := by
  unfold gBias; norm_num [binEntBits_zero]

theorem gBias_continuous : Continuous gBias := by
  unfold gBias
  exact continuous_const.sub (binEntBits_continuous.comp
    ((continuous_const.sub continuous_id).div_const 2))

theorem gBias_one_sub_two_mul (x : ℝ) : gBias (1 - 2 * x) = 1 - binEntBits x := by
  unfold gBias; congr 2; ring

theorem gBias_strictMonoOn : StrictMonoOn gBias (Icc 0 1) := by
  intro a ha b hb hab
  have h := binEntBits_strictMonoOn (a := (1 - b) / 2) (b := (1 - a) / 2)
    ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
    (by linarith)
  unfold gBias; linarith

theorem gBias_mem {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : gBias z ∈ Icc (0 : ℝ) 1 := by
  have h := binEntBits_mem (x := (1 - z) / 2) (by linarith [hz.2]) (by linarith [hz.1])
  unfold gBias; constructor <;> linarith [h.1, h.2]

/-- `h⁻¹(1 - g(z)) = (1 - |z|)/2` on `[-1,1]`. -/
theorem hInv_one_sub_gBias {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    hInv (1 - gBias z) = (1 - |z|) / 2 := by
  have e : 1 - gBias z = binEntBits ((1 - z) / 2) := by unfold gBias; ring
  rw [e, hInv_binEntBits' (by linarith [hz.2]) (by linarith [hz.1])]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]; ring

/-- The inverse of `g` on `[0,1]`: `g⁻¹(d) = 1 - 2 h⁻¹(1 - d)`. -/
def gInv (d : ℝ) : ℝ := 1 - 2 * hInv (1 - d)

theorem gInv_mem (d : ℝ) : gInv d ∈ Icc (0 : ℝ) 1 := by
  have h := hInv_mem (1 - d)
  unfold gInv; constructor <;> linarith [h.1, h.2]

theorem gBias_gInv {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) : gBias (gInv d) = d := by
  unfold gInv
  rw [gBias_one_sub_two_mul, binEntBits_hInv_of_mem (by linarith) (by linarith)]; ring

theorem gInv_gBias {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : gInv (gBias z) = z := by
  unfold gInv
  rw [hInv_one_sub_gBias ⟨by linarith [hz.1], hz.2⟩, abs_of_nonneg hz.1]; ring

theorem gInv_mono : Monotone gInv := fun a b hab => by
  have := hInv_mono (show 1 - b ≤ 1 - a by linarith)
  unfold gInv; linarith

theorem gInv_clamp01 (d : ℝ) : gInv (clamp01 d) = gInv d := by
  unfold gInv; rw [← clamp01_one_sub, hInv_clamp01]

theorem gInv_lt_of_lt {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b) :
    gInv a < gInv b := by
  have h := gBias_strictMonoOn.lt_iff_lt (gInv_mem a) (gInv_mem b)
  rw [gBias_gInv ha.1 ha.2, gBias_gInv hb.1 hb.2] at h
  exact h.1 hab

/-! ## The one-step curve `φ` -/

/-- `φ_q(d) = 1 - h(q * h⁻¹(1 - d))`: the deficit after one flip of rate `q` of a bit with deficit
`d` (eq. (function) with `s = 1`, `t = 1`, `p = q`). -/
def gerberPhi (q d : ℝ) : ℝ := 1 - binEntBits (bconv q (hInv (1 - d)))

/-- `φ_q = g ∘ (r ·) ∘ g⁻¹` with `r = 1 - 2q`, on the whole line. -/
theorem gerberPhi_eq_gBias (q d : ℝ) : gerberPhi q d = gBias ((1 - 2 * q) * gInv d) := by
  unfold gerberPhi gBias gInv
  rw [bconv_eq]

/-- The same with `|r|`: `φ_q` depends on `q` only through `|1 - 2q|`. -/
theorem gerberPhi_eq_gBias_abs (q d : ℝ) : gerberPhi q d = gBias (|1 - 2 * q| * gInv d) := by
  rw [gerberPhi_eq_gBias, ← gBias_abs, abs_mul, abs_of_nonneg (gInv_mem d).1]

/-- The paper's definition of `φ`: `φ(g(z)) = g(rz)` with `r = 1 - 2q` (here for `z ∈ [-1,1]`). -/
theorem gerberPhi_gBias (q : ℝ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    gerberPhi q (gBias z) = gBias ((1 - 2 * q) * z) := by
  unfold gerberPhi
  rw [hInv_one_sub_gBias hz, bconv_eq]
  have e : (1 - (1 - 2 * q) * (1 - 2 * ((1 - |z|) / 2))) / 2 = (1 - (1 - 2 * q) * |z|) / 2 := by
    ring
  rw [e]
  change gBias ((1 - 2 * q) * |z|) = _
  rcases abs_choice z with h | h <;> rw [h]
  rw [← gBias_neg]; congr 1; ring

/-- The single-bit fact: one flip of rate `q` maps the deficit `1 - h(x)` of a bit with
`Pr[1] = x` to the deficit `1 - h(q * x)` of the output. -/
theorem gerberPhi_binEntBits (q : ℝ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    gerberPhi q (1 - binEntBits x) = 1 - binEntBits (bconv q x) := by
  rw [← gBias_one_sub_two_mul, gerberPhi_gBias q ⟨by linarith, by linarith⟩, gBias, bconv_eq]

theorem gerberPhi_clamp01 (q d : ℝ) : gerberPhi q (clamp01 d) = gerberPhi q d := by
  rw [gerberPhi_eq_gBias, gerberPhi_eq_gBias, gInv_clamp01]

theorem gerberPhi_zero (q : ℝ) : gerberPhi q 0 = 0 := by
  unfold gerberPhi
  rw [sub_zero, hInv_one, bconv_eq]
  norm_num [binEntBits_half]

theorem gerberPhi_one (q : ℝ) : gerberPhi q 1 = 1 - binEntBits q := by
  unfold gerberPhi
  rw [sub_self, hInv_zero, bconv_zero]

/-- Composition of curves: `φ_{q₁} ∘ φ_{q₂} = φ_{q₁ * q₂}` (multiplying the sign biases). -/
theorem gerberPhi_comp (q₁ q₂ d : ℝ) (hq₂ : |1 - 2 * q₂| ≤ 1) :
    gerberPhi q₁ (gerberPhi q₂ d) = gerberPhi (bconv q₁ q₂) d := by
  have hz : (1 - 2 * q₂) * gInv d ∈ Icc (-1 : ℝ) 1 := by
    have h := gInv_mem d
    have : |(1 - 2 * q₂) * gInv d| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h.1]
      exact (mul_le_mul_of_nonneg_right hq₂ h.1).trans (by rw [one_mul]; exact h.2)
    exact abs_le.1 this
  rw [gerberPhi_eq_gBias q₂, gerberPhi_gBias q₁ hz, gerberPhi_eq_gBias, ← mul_assoc]
  congr 2
  rw [bconv_eq]; ring

end Irrev.Bridge
