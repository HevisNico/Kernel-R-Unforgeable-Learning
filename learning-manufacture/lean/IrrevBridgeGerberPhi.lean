import IrrevBridgeEntropy

/-! # Concavity of the one-step curve `φ` (the analytic heart of Mrs. Gerber's lemma)

With `g(z) = 1 - h((1-z)/2)` and `r = 1 - 2q`, the curve `φ = gerberPhi q` satisfies
`φ(g(z)) = g(rz)`. The paper proves concavity through `φ'(g(z)) = r artanh(rz)/artanh(z)` and
the monotonicity of a ratio of power series. Here, with `L(z) = 2 artanh z = log(1+z) - log(1-z)`
(`twoArtanh`), `g'(z) = L(z)/(2 log 2)` (`hasDerivAt_gBias`), and the ratio is handled by two
elementary derivative comparisons:

* `twoArtanh_comb_mono`, `twoArtanh_comb_anti`: `w ↦ L(rw) - k L(w)` has derivative
  `2/(1-w²) (m(w) - k)` with `m(w) = r(1-w²)/(1-r²w²)` nonincreasing, hence is monotone or
  antitone on `[a,b] ⊆ [0,1)` according to the sign of `k - m`.
* `mRat_mul_twoArtanh_le`: `m(z) L(z) ≤ L(rz)`; `twoArtanh_mul_le`: `L(rz) ≤ r L(z)`;
  `twoArtanh_ratio_anti`: `z ↦ L(rz)/L(z)` is nonincreasing on `(0,1)` (the paper's ratio claim).
* `gBias_slope` (Cauchy's mean value theorem): the chord slope of `φ` between `g(x)` and `g(y)` is
  `r L(rc)/L(c)` for some `c ∈ (x,y)`.

Main results, for `0 ≤ q ≤ 1` (`r = 1 - 2q ∈ [-1,1]`; `φ` only depends on `|r|`):
* `gerberPhi_concaveOn`: `φ` is concave on `[0,1]`.
* `gerberPhi_sub_le`, `gerberPhi_lipschitz`: for `a ≤ b` (any reals),
  `0 ≤ φ(b) - φ(a) ≤ r² (b - a)`; so `φ` is nondecreasing and `r²`-Lipschitz on `ℝ`
  (`φ(d) = φ(clamp d)`), with `φ(0) = 0` and `φ(1) = 1 - h(q)`.
* `gerberPhi_mem`: `φ(d) ∈ [0, 1 - h(q)]`; `le_gerberPhi_mul`: `λ φ(d) ≤ φ(λ d)` for
  `λ ∈ [0,1]`, `d ∈ [0,1]` (concavity and `φ(0) = 0`).
-/

noncomputable section

namespace Irrev.Bridge

open Real Set Irrev.Cap.Upper

/-! ## `L(z) = 2 artanh z` -/

/-- `L(z) = log(1+z) - log(1-z) = 2 artanh z` on `(-1,1)`. -/
def twoArtanh (z : ℝ) : ℝ := Real.log (1 + z) - Real.log (1 - z)

theorem twoArtanh_zero : twoArtanh 0 = 0 := by simp [twoArtanh]

theorem hasDerivAt_twoArtanh {z : ℝ} (h1 : -1 < z) (h2 : z < 1) :
    HasDerivAt twoArtanh (2 / (1 - z ^ 2)) z := by
  have ha : HasDerivAt (fun w => Real.log (1 + w)) (1 / (1 + z)) z :=
    ((hasDerivAt_id' z).const_add 1).log (by linarith)
  have hb : HasDerivAt (fun w => Real.log (1 - w)) (-1 / (1 - z)) z :=
    ((hasDerivAt_id' z).const_sub 1).log (by linarith)
  have hp : (1 : ℝ) + z ≠ 0 := by linarith
  have hm : (1 : ℝ) - z ≠ 0 := by linarith
  have hq : (1 : ℝ) - z ^ 2 ≠ 0 := by nlinarith
  refine (ha.sub hb).congr_deriv ?_
  field_simp
  ring

theorem continuousOn_twoArtanh {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    ContinuousOn twoArtanh (Icc a b) := fun z hz =>
  (hasDerivAt_twoArtanh (by linarith [hz.1]) (by linarith [hz.2])).continuousAt.continuousWithinAt

theorem twoArtanh_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : 0 < twoArtanh z :=
  sub_pos.2 (Real.log_lt_log (by linarith) (by linarith))

theorem twoArtanh_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : 0 ≤ twoArtanh z := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, twoArtanh_zero]
  · exact (twoArtanh_pos h h1).le

/-! ## Two derivative comparisons -/

theorem sq_mul_sq_lt_one {r w : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    r ^ 2 * w ^ 2 < 1 := by
  have h1 : r ^ 2 ≤ 1 := by nlinarith
  have h2 : w ^ 2 < 1 := by nlinarith
  exact (mul_le_of_le_one_left (sq_nonneg w) h1).trans_lt h2

theorem hasDerivAt_twoArtanh_comb {r k w : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hw0 : 0 ≤ w)
    (hw1 : w < 1) :
    HasDerivAt (fun w => twoArtanh (r * w) - k * twoArtanh w)
      (2 / (1 - w ^ 2) * (r * (1 - w ^ 2) / (1 - r ^ 2 * w ^ 2) - k)) w := by
  have hrw : r * w < 1 := by nlinarith
  have h1 : HasDerivAt (fun w => twoArtanh (r * w)) (2 / (1 - (r * w) ^ 2) * r) w :=
    (hasDerivAt_twoArtanh (by nlinarith) hrw).comp w (by simpa using (hasDerivAt_id' w).const_mul r)
  have h2 := (hasDerivAt_twoArtanh (z := w) (by linarith) hw1).const_mul k
  have hA : (1 : ℝ) - w ^ 2 ≠ 0 := by nlinarith
  have hB : (1 : ℝ) - r ^ 2 * w ^ 2 ≠ 0 := (sub_pos.2 (sq_mul_sq_lt_one hr0 hr1 hw0 hw1)).ne'
  have hB' : (1 : ℝ) - (r * w) ^ 2 ≠ 0 := by rw [mul_pow]; exact hB
  refine (h1.sub h2).congr_deriv ?_
  field_simp

/-- `m(w) = r(1-w²)/(1-r²w²)` is nonincreasing on `[0,1)`. -/
theorem mRat_anti {r w b : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hw0 : 0 ≤ w) (hwb : w ≤ b)
    (hb : b < 1) :
    r * (1 - b ^ 2) / (1 - r ^ 2 * b ^ 2) ≤ r * (1 - w ^ 2) / (1 - r ^ 2 * w ^ 2) := by
  have hB : 0 < 1 - r ^ 2 * w ^ 2 := sub_pos.2 (sq_mul_sq_lt_one hr0 hr1 hw0 (hwb.trans_lt hb))
  have hB' : 0 < 1 - r ^ 2 * b ^ 2 := sub_pos.2 (sq_mul_sq_lt_one hr0 hr1 (hw0.trans hwb) hb)
  rw [div_le_div_iff₀ hB' hB]
  have : 0 ≤ r * (1 - r ^ 2) * (b ^ 2 - w ^ 2) :=
    mul_nonneg (mul_nonneg hr0 (by nlinarith)) (by nlinarith)
  nlinarith

theorem twoArtanh_comb_mono {r k a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < 1) (hk : k ≤ r * (1 - b ^ 2) / (1 - r ^ 2 * b ^ 2)) :
    twoArtanh (r * a) - k * twoArtanh a ≤ twoArtanh (r * b) - k * twoArtanh b := by
  have hmono : MonotoneOn (fun w => twoArtanh (r * w) - k * twoArtanh w) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f' := fun w => 2 / (1 - w ^ 2) * (r * (1 - w ^ 2) / (1 - r ^ 2 * w ^ 2) - k)) ?_ ?_ ?_
    · intro w hw
      exact (hasDerivAt_twoArtanh_comb (k := k) hr0 hr1 (ha.trans hw.1)
        (hw.2.trans_lt hb)).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      exact (hasDerivAt_twoArtanh_comb (k := k) hr0 hr1 (ha.trans hw.1.le)
        (hw.2.trans hb)).hasDerivWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      have hw0 : 0 ≤ w := ha.trans hw.1.le
      have hw1 : w < 1 := hw.2.trans hb
      have hA : 0 < 1 - w ^ 2 := by nlinarith
      exact mul_nonneg (div_nonneg zero_le_two hA.le)
        (sub_nonneg.2 (hk.trans (mRat_anti hr0 hr1 hw0 hw.2.le hb)))
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem twoArtanh_comb_anti {r k a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < 1) (hk : r * (1 - a ^ 2) / (1 - r ^ 2 * a ^ 2) ≤ k) :
    twoArtanh (r * b) - k * twoArtanh b ≤ twoArtanh (r * a) - k * twoArtanh a := by
  have hanti : AntitoneOn (fun w => twoArtanh (r * w) - k * twoArtanh w) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (f' := fun w => 2 / (1 - w ^ 2) * (r * (1 - w ^ 2) / (1 - r ^ 2 * w ^ 2) - k)) ?_ ?_ ?_
    · intro w hw
      exact (hasDerivAt_twoArtanh_comb (k := k) hr0 hr1 (ha.trans hw.1)
        (hw.2.trans_lt hb)).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      exact (hasDerivAt_twoArtanh_comb (k := k) hr0 hr1 (ha.trans hw.1.le)
        (hw.2.trans hb)).hasDerivWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      have hw1 : w < 1 := hw.2.trans hb
      have hA : 0 < 1 - w ^ 2 := by nlinarith [ha.trans hw.1.le]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_two hA.le)
        (sub_nonpos.2 ((mRat_anti hr0 hr1 ha hw.1.le hw1).trans hk))
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- `m(z) L(z) ≤ L(rz)` for `z ∈ [0,1)`. -/
theorem mRat_mul_twoArtanh_le {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    r * (1 - z ^ 2) / (1 - r ^ 2 * z ^ 2) * twoArtanh z ≤ twoArtanh (r * z) := by
  have h := twoArtanh_comb_mono (k := r * (1 - z ^ 2) / (1 - r ^ 2 * z ^ 2)) hr0 hr1 le_rfl hz0
    hz1 le_rfl
  simp only [mul_zero, twoArtanh_zero, sub_zero] at h
  linarith

/-- `L(rz) ≤ r L(z)` for `r, z ∈ [0,1)`: this gives the Lipschitz constant `r²`. -/
theorem twoArtanh_mul_le {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    twoArtanh (r * z) ≤ r * twoArtanh z := by
  have h := twoArtanh_comb_anti (k := r) hr0 hr1 le_rfl hz0 hz1 (by simp)
  simp only [mul_zero, twoArtanh_zero, sub_zero] at h
  linarith

/-- The ratio `L(rz)/L(z) = artanh(rz)/artanh(z)` is nonincreasing on `(0,1)`, in cross-multiplied
form. -/
theorem twoArtanh_ratio_anti {r c₁ c₂ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc₁ : 0 < c₁)
    (h12 : c₁ ≤ c₂) (hc₂ : c₂ < 1) :
    twoArtanh (r * c₂) * twoArtanh c₁ ≤ twoArtanh (r * c₁) * twoArtanh c₂ := by
  have hL1 : 0 < twoArtanh c₁ := twoArtanh_pos hc₁ (h12.trans_lt hc₂)
  set k := twoArtanh (r * c₁) / twoArtanh c₁ with hk_def
  have hk : r * (1 - c₁ ^ 2) / (1 - r ^ 2 * c₁ ^ 2) ≤ k := by
    rw [hk_def, le_div_iff₀ hL1]
    exact mRat_mul_twoArtanh_le hr0 hr1 hc₁.le (h12.trans_lt hc₂)
  have h := twoArtanh_comb_anti hr0 hr1 hc₁.le h12 hc₂ hk
  have e : twoArtanh (r * c₁) - k * twoArtanh c₁ = 0 := by
    rw [hk_def, div_mul_cancel₀ _ hL1.ne']; ring
  have h3 : twoArtanh (r * c₂) ≤ k * twoArtanh c₂ := by linarith
  calc twoArtanh (r * c₂) * twoArtanh c₁ ≤ k * twoArtanh c₂ * twoArtanh c₁ :=
        mul_le_mul_of_nonneg_right h3 hL1.le
    _ = twoArtanh (r * c₁) * twoArtanh c₂ := by
        rw [hk_def]; field_simp

/-! ## The derivative of `g` and the chord slopes of `φ` -/

theorem hasDerivAt_gBias {z : ℝ} (h1 : -1 < z) (h2 : z < 1) :
    HasDerivAt gBias (twoArtanh z / (2 * Real.log 2)) z := by
  have hp : HasDerivAt (fun w : ℝ => (1 - w) / 2) (-1 / 2) z :=
    ((hasDerivAt_id' z).const_sub 1).div_const 2
  have hb := (Real.hasDerivAt_binEntropy (p := (1 - z) / 2) (by intro h; linarith)
    (by intro h; linarith)).comp z hp
  have hg := (hb.div_const (Real.log 2)).const_sub 1
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e1 : Real.log (1 - (1 - z) / 2) = Real.log (1 + z) - Real.log 2 := by
    rw [← Real.log_div (by linarith) two_ne_zero]; congr 1; ring
  have e2 : Real.log ((1 - z) / 2) = Real.log (1 - z) - Real.log 2 :=
    Real.log_div (by linarith) two_ne_zero
  refine hg.congr_deriv ?_
  rw [e1, e2, twoArtanh]
  field_simp
  ring

/-- Cauchy's mean value theorem for `g` and `g(ρ ·)`: the chord slope of `φ` between `g(x)` and
`g(y)` is `ρ L(ρc)/L(c)` for some `c ∈ (x,y)`. -/
theorem gBias_slope {ρ x y : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) :
    ∃ c ∈ Ioo x y, gBias (ρ * y) - gBias (ρ * x) =
      (gBias y - gBias x) * (ρ * twoArtanh (ρ * c) / twoArtanh c) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c, hc, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope gBias
    (fun z => twoArtanh z / (2 * Real.log 2)) hxy gBias_continuous.continuousOn
    (fun c hc => hasDerivAt_gBias (by linarith [hc.1]) (by linarith [hc.2]))
    (fun z => gBias (ρ * z)) (fun z => twoArtanh (ρ * z) / (2 * Real.log 2) * ρ)
    (gBias_continuous.comp (continuous_const_mul ρ)).continuousOn
    (fun c hc => (hasDerivAt_gBias (z := ρ * c) (by nlinarith [hc.1])
      (by nlinarith [hc.1, hc.2])).comp c (by simpa using (hasDerivAt_id' c).const_mul ρ))
  refine ⟨c, hc, ?_⟩
  have hL : 0 < twoArtanh c := twoArtanh_pos (by linarith [hc.1]) (by linarith [hc.2])
  field_simp at h ⊢
  linarith

/-! ## Concavity and Lipschitz bound of `φ` -/

/-- The chord slope of `z ↦ g(ρ g⁻¹(z))` lies in `[0, ρ²]`. -/
theorem gBias_comp_sub_le {ρ a b : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    0 ≤ gBias (ρ * gInv b) - gBias (ρ * gInv a) ∧
      gBias (ρ * gInv b) - gBias (ρ * gInv a) ≤ ρ ^ 2 * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have hxy := gInv_lt_of_lt ha hb h
  obtain ⟨c, hc, e⟩ := gBias_slope hρ0 hρ1 (gInv_mem a).1 hxy (gInv_mem b).2
  rw [gBias_gInv hb.1 hb.2, gBias_gInv ha.1 ha.2] at e
  have hc0 : 0 < c := lt_of_le_of_lt (gInv_mem a).1 hc.1
  have hc1 : c < 1 := lt_of_lt_of_le hc.2 (gInv_mem b).2
  have hL : 0 < twoArtanh c := twoArtanh_pos hc0 hc1
  have hS0 : 0 ≤ ρ * twoArtanh (ρ * c) / twoArtanh c :=
    div_nonneg (mul_nonneg hρ0 (twoArtanh_nonneg (by positivity) (by nlinarith))) hL.le
  have hS1 : ρ * twoArtanh (ρ * c) / twoArtanh c ≤ ρ ^ 2 := by
    rw [div_le_iff₀ hL]
    have := twoArtanh_mul_le hρ0 hρ1 hc0.le hc1
    nlinarith
  rw [e]
  exact ⟨mul_nonneg (by linarith) hS0, by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS1 (by linarith)⟩

theorem concaveOn_gBias_comp {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ConcaveOn ℝ (Icc 0 1) (fun d => gBias (ρ * gInv d)) := by
  refine concaveOn_iff_slope_anti_adjacent.2 ⟨convex_Icc 0 1, ?_⟩
  intro a b d ha hd hab hbd
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hd.2]⟩
  have hxy := gInv_lt_of_lt ha hb hab
  have hyw := gInv_lt_of_lt hb hd hbd
  obtain ⟨c₁, hc₁, e₁⟩ := gBias_slope hρ0 hρ1 (gInv_mem a).1 hxy (gInv_mem b).2
  obtain ⟨c₂, hc₂, e₂⟩ := gBias_slope hρ0 hρ1 (gInv_mem b).1 hyw (gInv_mem d).2
  rw [gBias_gInv hb.1 hb.2, gBias_gInv ha.1 ha.2] at e₁
  rw [gBias_gInv hd.1 hd.2, gBias_gInv hb.1 hb.2] at e₂
  rw [e₁, e₂, mul_div_cancel_left₀ _ (by linarith : d - b ≠ 0),
    mul_div_cancel_left₀ _ (by linarith : b - a ≠ 0)]
  have hc₁0 : 0 < c₁ := lt_of_le_of_lt (gInv_mem a).1 hc₁.1
  have h12 : c₁ ≤ c₂ := (hc₁.2.trans hc₂.1).le
  have hc₂1 : c₂ < 1 := lt_of_lt_of_le hc₂.2 (gInv_mem d).2
  have hL1 : 0 < twoArtanh c₁ := twoArtanh_pos hc₁0 (h12.trans_lt hc₂1)
  have hL2 : 0 < twoArtanh c₂ := twoArtanh_pos (hc₁0.trans_le h12) hc₂1
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hρ0
  rw [div_le_div_iff₀ hL2 hL1]
  exact twoArtanh_ratio_anti hρ0 hρ1 hc₁0 h12 hc₂1

/-- `φ` is concave on `[0,1]` (Mrs. Gerber's lemma, scalar form). -/
theorem gerberPhi_concaveOn {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ConcaveOn ℝ (Icc 0 1) (gerberPhi q) := by
  have h := abs_one_sub_two_mul_le hq0 hq1
  have e : gerberPhi q = fun d => gBias (|1 - 2 * q| * gInv d) :=
    funext (gerberPhi_eq_gBias_abs q)
  rw [e]
  exact concaveOn_gBias_comp (abs_nonneg _) h

/-- `φ` is nondecreasing and `r²`-Lipschitz on the whole line: `0 ≤ φ(b) - φ(a) ≤ r²(b - a)` for
`a ≤ b`, `r = 1 - 2q`. -/
theorem gerberPhi_sub_le {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hab : a ≤ b) :
    0 ≤ gerberPhi q b - gerberPhi q a ∧
      gerberPhi q b - gerberPhi q a ≤ (1 - 2 * q) ^ 2 * (b - a) := by
  rw [← gerberPhi_clamp01 q a, ← gerberPhi_clamp01 q b, gerberPhi_eq_gBias_abs,
    gerberPhi_eq_gBias_abs]
  have h := gBias_comp_sub_le (abs_nonneg (1 - 2 * q)) (abs_one_sub_two_mul_le hq0 hq1)
    (clamp01_mem a) (clamp01_mem b) (clamp01_mono hab)
  rw [sq_abs] at h
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (clamp01_sub_le hab) (sq_nonneg _)

theorem gerberPhi_mono {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Monotone (gerberPhi q) :=
  fun _ _ hab => sub_nonneg.1 (gerberPhi_sub_le hq0 hq1 hab).1

theorem gerberPhi_lipschitz {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |gerberPhi q a - gerberPhi q b| ≤ (1 - 2 * q) ^ 2 * |a - b| := by
  rcases le_total a b with h | h
  · have := gerberPhi_sub_le hq0 hq1 h
    rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact this.2
  · have := gerberPhi_sub_le hq0 hq1 h
    rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
    exact this.2

theorem gerberPhi_mem {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (d : ℝ) :
    gerberPhi q d ∈ Icc 0 (1 - binEntBits q) := by
  rw [← gerberPhi_clamp01]
  have h := clamp01_mem d
  have h0 := gerberPhi_mono hq0 hq1 h.1
  have h1 := gerberPhi_mono hq0 hq1 h.2
  rw [gerberPhi_zero] at h0
  rw [gerberPhi_one] at h1
  exact ⟨h0, h1⟩

theorem gerberPhi_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (d : ℝ) : 0 ≤ gerberPhi q d :=
  (gerberPhi_mem hq0 hq1 d).1

theorem gerberPhi_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (d : ℝ) : gerberPhi q d ≤ 1 := by
  have h := (gerberPhi_mem hq0 hq1 d).2
  linarith [binEntBits_nonneg hq0 hq1]

/-- Concavity and `φ(0) = 0`: `λ φ(d) ≤ φ(λ d)` for `λ, d ∈ [0,1]`. -/
theorem le_gerberPhi_mul {q l d : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : l * gerberPhi q d ≤ gerberPhi q (l * d) := by
  have h := (gerberPhi_concaveOn hq0 hq1).2 (x := d) (y := 0) ⟨hd0, hd1⟩ ⟨le_rfl, zero_le_one⟩
    hl0 (by linarith : 0 ≤ 1 - l) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, gerberPhi_zero] at h
  exact h

end Irrev.Bridge
