import IrrevBridgeGerberPhi

/-! # The cost curve `F_{s,t}` of eq. (function) and its properties

`curveF p s t z = F_{s,t}(z) = s [1 - h(p_t * h⁻¹(1 - min{z/s, 1}))]` for `s > 0`, and
`F_{s,t} = 0` for `s ≤ 0` (the paper sets `F_{0,t} = 0`; negative `s` never occurs). Values
`z < 0` are allowed and give `0` (`h⁻¹` is constant outside `[0,1]`). Throughout `0 ≤ p ≤ 1`,
`r = 1 - 2p`, `t, l ∈ ℕ`.

* `curveF_of_pos`: `F_{s,t}(z) = s φ_{p_t}(min{z/s,1})` with `φ = gerberPhi`.
* `curveF_nonneg`, `curveF_le_sat` (saturation value `F_{s,t}(z) ≤ s(1 - h(p_t))`),
  `curveF_sat` (equality for `z ≥ s > 0`).
* `curveF_mono_right`: nondecreasing in `z`; `curveF_lipschitz`: `r^{2t}`-Lipschitz in `z`.
* `curveF_mono_left`: nondecreasing in `s` (concavity of `φ` and `φ(0) = 0`).
* `curveF_mul`: homogeneity `F_{cs,t}(cz) = c F_{s,t}(z)` for `c ≥ 0`.
* `curveF_continuous`: joint continuity in `(s, z)`.
* `curveF_semigroup`: eq. (semigroup), `F_{s,t}(F_{s,l}(z)) = F_{s,t+l}(z)`.
* `curveF_one_eq`: `F_{N,1}(d) = N φ_p(d/N)` for `0 < N`, `d ≤ N` (the form used in (mgl)).
-/

noncomputable section

namespace Irrev.Bridge

open Real Set Irrev.Cap.Upper

/-- Eq. (function): `F_{s,t}(z) = s [1 - h(p_t * h⁻¹(1 - min{z/s,1}))]` for `s > 0`, and `0` for
`s ≤ 0`. -/
def curveF (p s : ℝ) (t : ℕ) (z : ℝ) : ℝ :=
  if 0 < s then s * (1 - binEntBits (bconv (ptime p t) (hInv (1 - min (z / s) 1)))) else 0

variable {p : ℝ}

theorem curveF_of_pos {s : ℝ} (hs : 0 < s) (t : ℕ) (z : ℝ) :
    curveF p s t z = s * gerberPhi (ptime p t) (min (z / s) 1) := by
  simp [curveF, hs, gerberPhi]

theorem curveF_of_nonpos {s : ℝ} (hs : s ≤ 0) (t : ℕ) (z : ℝ) : curveF p s t z = 0 := by
  simp [curveF, not_lt.2 hs]

theorem curveF_zero_left (t : ℕ) (z : ℝ) : curveF p 0 t z = 0 := curveF_of_nonpos le_rfl t z

section Props

variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hp0 hp1

theorem curveF_nonneg (s : ℝ) (t : ℕ) (z : ℝ) : 0 ≤ curveF p s t z := by
  rcases le_or_gt s 0 with hs | hs
  · rw [curveF_of_nonpos hs]
  · have h := ptime_mem hp0 hp1 t
    rw [curveF_of_pos hs]
    exact mul_nonneg hs.le (gerberPhi_nonneg h.1 h.2 _)

/-- The saturation value: `F_{s,t}(z) ≤ s (1 - h(p_t))`. -/
theorem curveF_le_sat {s : ℝ} (hs : 0 ≤ s) (t : ℕ) (z : ℝ) :
    curveF p s t z ≤ s * (1 - binEntBits (ptime p t)) := by
  have h := ptime_mem hp0 hp1 t
  rcases hs.eq_or_lt with hs | hs
  · rw [← hs, curveF_zero_left, zero_mul]
  · rw [curveF_of_pos hs]
    exact mul_le_mul_of_nonneg_left (gerberPhi_mem h.1 h.2 _).2 hs.le

theorem curveF_le_self {s : ℝ} (hs : 0 ≤ s) (t : ℕ) (z : ℝ) : curveF p s t z ≤ s := by
  have h := ptime_mem hp0 hp1 t
  have := curveF_le_sat hp0 hp1 hs t z
  nlinarith [binEntBits_nonneg h.1 h.2]

omit hp0 hp1 in
/-- Saturation is attained for `z ≥ s`. -/
theorem curveF_sat {s z : ℝ} (hs : 0 < s) (hz : s ≤ z) (t : ℕ) :
    curveF p s t z = s * (1 - binEntBits (ptime p t)) := by
  rw [curveF_of_pos hs, min_eq_right ((one_le_div hs).2 hz), gerberPhi_one]

/-- `F_{s,t}` is nondecreasing in `z`. -/
theorem curveF_mono_right (s : ℝ) (t : ℕ) : Monotone (curveF p s t) := by
  intro a b hab
  rcases le_or_gt s 0 with hs | hs
  · rw [curveF_of_nonpos hs, curveF_of_nonpos hs]
  · have h := ptime_mem hp0 hp1 t
    rw [curveF_of_pos hs, curveF_of_pos hs]
    exact mul_le_mul_of_nonneg_left (gerberPhi_mono h.1 h.2
      (min_le_min (div_le_div_of_nonneg_right hab hs.le) le_rfl)) hs.le

/-- `F_{s,t}` is `r^{2t}`-Lipschitz in `z`, `r = 1 - 2p`. -/
theorem curveF_lipschitz (s : ℝ) (t : ℕ) (z z' : ℝ) :
    |curveF p s t z - curveF p s t z'| ≤ (1 - 2 * p) ^ (2 * t) * |z - z'| := by
  rcases le_or_gt s 0 with hs | hs
  · rw [curveF_of_nonpos hs, curveF_of_nonpos hs, sub_self, abs_zero]
    exact mul_nonneg (by rw [pow_mul]; positivity) (abs_nonneg _)
  · have h := ptime_mem hp0 hp1 t
    rw [curveF_of_pos hs, curveF_of_pos hs, ← mul_sub, abs_mul, abs_of_pos hs]
    have h1 := gerberPhi_lipschitz (a := min (z / s) 1) (b := min (z' / s) 1) h.1 h.2
    rw [one_sub_two_mul_ptime, ← pow_mul, mul_comm t 2] at h1
    have h2 : |min (z / s) 1 - min (z' / s) 1| ≤ |z - z'| / s := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hs]
    calc s * |gerberPhi (ptime p t) (min (z / s) 1) - gerberPhi (ptime p t) (min (z' / s) 1)|
        ≤ s * ((1 - 2 * p) ^ (2 * t) * (|z - z'| / s)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
            (by rw [pow_mul]; positivity))) hs.le
      _ = (1 - 2 * p) ^ (2 * t) * |z - z'| := by field_simp

omit hp0 hp1 in
/-- The key inequality behind monotonicity in `s`: `λ φ(min{y,1}) ≤ φ(min{λy,1})`. -/
theorem le_gerberPhi_min_mul {q l y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : l * gerberPhi q (min y 1) ≤ gerberPhi q (min (l * y) 1) := by
  have hφ1 : 0 ≤ gerberPhi q 1 := gerberPhi_nonneg hq0 hq1 1
  rcases le_total y 0 with hy | hy
  · have e : gerberPhi q (min y 1) = 0 := by
      rw [min_eq_left (by linarith), ← gerberPhi_clamp01, clamp01, min_eq_left (by linarith),
        max_eq_left hy, gerberPhi_zero]
    rw [e, mul_zero]; exact gerberPhi_nonneg hq0 hq1 _
  rcases le_total y 1 with hy1 | hy1
  · rw [min_eq_left hy1, min_eq_left (by nlinarith)]
    exact le_gerberPhi_mul hq0 hq1 hl0 hl1 hy hy1
  · rw [min_eq_right hy1]
    rcases le_total 1 (l * y) with hly | hly
    · rw [min_eq_right hly]; nlinarith
    · rw [min_eq_left hly]
      calc l * gerberPhi q 1 ≤ (l * y) * gerberPhi q 1 :=
            mul_le_mul_of_nonneg_right (by nlinarith) hφ1
        _ ≤ gerberPhi q (l * y * 1) :=
            le_gerberPhi_mul hq0 hq1 (by nlinarith) hly zero_le_one le_rfl
        _ = gerberPhi q (l * y) := by rw [mul_one]

/-- `F_{s,t}(z)` is nondecreasing in `s`. -/
theorem curveF_mono_left (t : ℕ) (z : ℝ) : Monotone fun s => curveF p s t z := by
  intro s₁ s₂ h12
  simp only
  rcases le_or_gt s₁ 0 with hs | hs
  · rw [curveF_of_nonpos hs]; exact curveF_nonneg hp0 hp1 _ _ _
  have hs₂ : 0 < s₂ := hs.trans_le h12
  have h := ptime_mem hp0 hp1 t
  rw [curveF_of_pos hs, curveF_of_pos hs₂]
  have hl0 : 0 ≤ s₁ / s₂ := div_nonneg hs.le hs₂.le
  have hl1 : s₁ / s₂ ≤ 1 := (div_le_one hs₂).2 h12
  have key := le_gerberPhi_min_mul (y := z / s₁) h.1 h.2 hl0 hl1
  have e : s₁ / s₂ * (z / s₁) = z / s₂ := by field_simp
  rw [e] at key
  calc s₁ * gerberPhi (ptime p t) (min (z / s₁) 1)
      = s₂ * (s₁ / s₂ * gerberPhi (ptime p t) (min (z / s₁) 1)) := by field_simp
    _ ≤ s₂ * gerberPhi (ptime p t) (min (z / s₂) 1) := mul_le_mul_of_nonneg_left key hs₂.le

/-- Eq. (semigroup): `F_{s,t}(F_{s,l}(z)) = F_{s,t+l}(z)` (multiplying sign biases, including
the saturation at `z = s`). -/
theorem curveF_semigroup (s : ℝ) (t l : ℕ) (z : ℝ) :
    curveF p s t (curveF p s l z) = curveF p s (t + l) z := by
  rcases le_or_gt s 0 with hs | hs
  · rw [curveF_of_nonpos hs, curveF_of_nonpos hs]
  have hl := ptime_mem hp0 hp1 l
  have hr : |1 - 2 * ptime p l| ≤ 1 := abs_one_sub_two_mul_le hl.1 hl.2
  rw [curveF_of_pos hs l, curveF_of_pos hs t, curveF_of_pos hs (t + l),
    mul_div_cancel_left₀ _ hs.ne', min_eq_left (gerberPhi_le_one hl.1 hl.2 _),
    gerberPhi_comp _ _ _ hr, bconv_ptime]

/-- Joint continuity of `(s, z) ↦ F_{s,t}(z)`. -/
theorem curveF_continuous (t : ℕ) : Continuous fun x : ℝ × ℝ => curveF p x.1 t x.2 := by
  have h := ptime_mem hp0 hp1 t
  set q := ptime p t
  have hφ : Continuous (gerberPhi q) := by
    have hL : LipschitzWith ⟨(1 - 2 * q) ^ 2, sq_nonneg _⟩ (gerberPhi q) :=
      LipschitzWith.of_dist_le_mul fun a b => by
        rw [Real.dist_eq, Real.dist_eq]; exact gerberPhi_lipschitz h.1 h.2
    exact hL.continuous
  have hψ : Continuous fun y : ℝ => gerberPhi q (min y 1) := hφ.comp (continuous_id.min
    continuous_const)
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, z₀⟩
  rcases lt_trichotomy s₀ 0 with hs | hs | hs
  · have hev : (fun x : ℝ × ℝ => curveF p x.1 t x.2) =ᶠ[nhds (s₀, z₀)] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show (s₀, z₀) ∈ {x : ℝ × ℝ | x.1 < 0} from hs)] with x hx
      exact curveF_of_nonpos hx.le t x.2
    exact continuousAt_const.congr hev.symm
  · subst hs
    have hb : ∀ x : ℝ × ℝ, |curveF p x.1 t x.2| ≤ |x.1| := by
      intro x
      rw [abs_of_nonneg (curveF_nonneg hp0 hp1 _ _ _)]
      rcases le_or_gt x.1 0 with hx | hx
      · rw [curveF_of_nonpos hx]; exact abs_nonneg _
      · exact (curveF_le_self hp0 hp1 hx.le t _).trans (le_abs_self _)
    have h0 : curveF p (0, z₀).1 t (0, z₀).2 = 0 := curveF_zero_left t z₀
    rw [ContinuousAt, h0]
    have hfst : Filter.Tendsto (fun x : ℝ × ℝ => |x.1|) (nhds (0, z₀)) (nhds 0) := by
      have hc : Continuous fun x : ℝ × ℝ => |x.1| := continuous_fst.abs
      have := hc.tendsto ((0 : ℝ), z₀)
      simpa using this
    exact squeeze_zero_norm (fun x => by rw [Real.norm_eq_abs]; exact hb x) hfst
  · have hev : (fun x : ℝ × ℝ => curveF p x.1 t x.2) =ᶠ[nhds (s₀, z₀)]
        fun x => x.1 * gerberPhi q (min (x.2 / x.1) 1) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (s₀, z₀) ∈ {x : ℝ × ℝ | 0 < x.1} from hs)] with x hx
      exact curveF_of_pos hx t x.2
    refine ContinuousAt.congr ?_ hev.symm
    exact continuous_fst.continuousAt.mul (hψ.continuousAt.comp
      (continuous_snd.continuousAt.div continuous_fst.continuousAt hs.ne'))

end Props

/-- Homogeneity: `F_{cs,t}(cz) = c F_{s,t}(z)` for `c ≥ 0`. -/
theorem curveF_mul {c : ℝ} (hc : 0 ≤ c) (s : ℝ) (t : ℕ) (z : ℝ) :
    curveF p (c * s) t (c * z) = c * curveF p s t z := by
  rcases hc.eq_or_lt with hc | hc
  · rw [← hc, zero_mul, curveF_zero_left, zero_mul]
  rcases le_or_gt s 0 with hs | hs
  · rw [curveF_of_nonpos hs, curveF_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hs), mul_zero]
  · rw [curveF_of_pos hs, curveF_of_pos (mul_pos hc hs), mul_div_mul_left _ _ hc.ne']
    ring

/-- `F_{N,1}(d) = N φ_p(d/N)` when `0 < N` and `d ≤ N`. -/
theorem curveF_one_eq {N d : ℝ} (hN : 0 < N) (hd : d ≤ N) :
    curveF p N 1 d = N * gerberPhi p (d / N) := by
  rw [curveF_of_pos hN, ptime_one, min_eq_left ((div_le_one hN).2 hd)]

end Irrev.Bridge
