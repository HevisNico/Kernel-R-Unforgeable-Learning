module

public import LeakCodesWindow
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Intermediate and high costs

Part of the section "Summing the remaining weights" of the paper on one-bit leakage from shifted
tables. The cost of a word with positive weight is `h_w = -ln P_w / |supp w|`, so that
`P_w^{t/s} = e^{-t h_w}` (`rpow_eq_exp`).

* `interm_exponent`: the exponent inequality `k ln(1+Q) - t ln Q ≤ -√t` behind the window count,
  for `Q ≤ e t^{1/4}`, `ln Q > A/√t` and `k ≤ b - t(1 + 1/Q) + 1`.
* `interm_sum`: words with `A/√t < h_w ≤ ln t^{1/4}` contribute
  `≤ (t ln t^{1/4} + 2) · 7 e b (t+1) e^{-√t}` (grouping by `⌈t h_w⌉` and `window_count`).
* `high_sum`: words with `h_w > H` and `2t - s ≥ g` contribute `≤ 2^b e^{-gH}` (by `proj_bound`).
* `count_low_cost`: the near-binary count of `near_binary_card` for words with `h_w ≤ H`. -/

@[expose] public section
noncomputable section

open Finset Filter Real

namespace Leak.Codes

/-- `ln Q ≥ 2(Q-1)/(Q+1)` for `Q ≥ 1`, from the series of `artanh`. -/
theorem log_ge_two_mul (Q : ℝ) (hQ : 1 ≤ Q) : 2 * (Q - 1) / (Q + 1) ≤ Real.log Q := by
  set x := (Q - 1) / (Q + 1) with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (show |x| < 1 by rw [abs_of_nonneg hx0]; exact hx1)
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  have e : Real.log (1 + x) - Real.log (1 - x) = Real.log Q := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    rw [hx]; field_simp; ring
  rw [e] at h0
  simp only [CharP.cast_eq_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at h0
  rw [hx] at h0
  linarith [show 2 * ((Q - 1) / (Q + 1)) = 2 * (Q - 1) / (Q + 1) by ring]

/-- `(1+y) ln(1+y) ≤ 2 ln 2 · y` for `0 ≤ y ≤ 1`, by convexity of `x ln x`. -/
theorem one_add_mul_log_le (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 + y) * Real.log (1 + y) ≤ 2 * Real.log 2 * y := by
  have h := Real.convexOn_mul_log.2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show 0 ≤ 1 - y by linarith) hy0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero] at h
  have e : (1 - y) * 1 + y * 2 = 1 + y := by ring
  rw [e] at h
  linarith

/-- The bracket of the intermediate-cost estimate:
`Q ln Q - (Q-1) ln(1+Q) ≥ (1 - ln 2) ln Q` for `Q ≥ 1`. -/
theorem bracket_ge (Q : ℝ) (hQ : 1 ≤ Q) :
    (1 - Real.log 2) * Real.log Q ≤ Q * Real.log Q - (Q - 1) * Real.log (1 + Q) := by
  have hQ0 : 0 < Q := by linarith
  have h1 := log_ge_two_mul Q hQ
  have h2 := one_add_mul_log_le (1 / Q) (by positivity) (by rw [div_le_one hQ0]; exact hQ)
  -- ln(1 + 1/Q) ≤ 2 ln 2 / (Q + 1)
  have h3 : Real.log (1 + 1 / Q) ≤ 2 * Real.log 2 / (Q + 1) := by
    rw [le_div_iff₀ (by linarith)]
    have e : (1 + 1 / Q) * Real.log (1 + 1 / Q) * Q = (Q + 1) * Real.log (1 + 1 / Q) := by
      field_simp
    have := mul_le_mul_of_nonneg_right h2 hQ0.le
    rw [e, show 2 * Real.log 2 * (1 / Q) * Q = 2 * Real.log 2 by field_simp] at this
    linarith
  have e : Real.log (1 + Q) = Real.log Q + Real.log (1 + 1 / Q) := by
    rw [← Real.log_mul hQ0.ne' (by positivity)]; congr 1; field_simp; ring
  rw [e]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ1 : 0 ≤ Q - 1 := by linarith
  have h4 : (Q - 1) * Real.log (1 + 1 / Q) ≤ Real.log 2 * Real.log Q := by
    calc (Q - 1) * Real.log (1 + 1 / Q) ≤ (Q - 1) * (2 * Real.log 2 / (Q + 1)) :=
          mul_le_mul_of_nonneg_left h3 hQ1
      _ = Real.log 2 * (2 * (Q - 1) / (Q + 1)) := by ring
      _ ≤ Real.log 2 * Real.log Q := mul_le_mul_of_nonneg_left h1 hl2.le
  nlinarith

theorem log_two_gt_half : (1:ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

theorem ten_log_two_le : 10 * Real.log 2 ≤ 7 := by
  have := Real.log_two_lt_d9; norm_num at this ⊢; linarith

/-- **The exponent estimate of "Intermediate costs"**: with `√t = r²`, `t = r⁴`,
`A = 16(1+c)`, a price `Q ≥ 1` with `A/√t ≤ ln Q` and `Q ≤ e t^{1/4}`, and
`k ≤ 1 + c√t + t(1 - 1/Q)`, one has `k ln(1+Q) - t ln Q ≤ -√t` once
`(4 + 2c) e ≤ (1 - ln 2) t^{1/4}`. -/
theorem interm_exponent (c r Q k : ℝ) (hc : 0 ≤ c) (hr : 1 ≤ r) (hQ : 1 ≤ Q)
    (hlow : 16 * (1 + c) / r ^ 2 ≤ Real.log Q) (hQup : Q ≤ Real.exp 1 * r)
    (hk : k ≤ 1 + c * r ^ 2 + r ^ 4 * (1 - 1 / Q))
    (hbig : (4 + 2 * c) * Real.exp 1 ≤ (1 - Real.log 2) * r) :
    k * Real.log (1 + Q) - r ^ 4 * Real.log Q ≤ -r ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hl1Q : 0 ≤ Real.log (1 + Q) := Real.log_nonneg (by linarith)
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hl2 := log_two_gt_half
  have h10 := ten_log_two_le
  have hbr := bracket_ge Q hQ
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  -- reduce to the bracket
  have hE : k * Real.log (1 + Q) - r ^ 4 * Real.log Q ≤
      (1 + c * r ^ 2) * Real.log (1 + Q) - (r ^ 4 / Q) * ((1 - Real.log 2) * Real.log Q) := by
    have h1 : k * Real.log (1 + Q) ≤ (1 + c * r ^ 2 + r ^ 4 * (1 - 1 / Q)) * Real.log (1 + Q) :=
      mul_le_mul_of_nonneg_right hk hl1Q
    have e : (1 + c * r ^ 2 + r ^ 4 * (1 - 1 / Q)) * Real.log (1 + Q) - r ^ 4 * Real.log Q
        = (1 + c * r ^ 2) * Real.log (1 + Q)
          - (r ^ 4 / Q) * (Q * Real.log Q - (Q - 1) * Real.log (1 + Q)) := by
      field_simp; ring
    have h2 : (r ^ 4 / Q) * ((1 - Real.log 2) * Real.log Q) ≤
        (r ^ 4 / Q) * (Q * Real.log Q - (Q - 1) * Real.log (1 + Q)) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    linarith
  rcases le_or_gt Q 2 with hQ2 | hQ2
  · -- small prices
    have hl3 : Real.log (1 + Q) ≤ 2 * Real.log 2 := by
      rw [← Real.log_rpow (by norm_num)]
      exact Real.log_le_log (by linarith) (by norm_num; linarith)
    have hA : (r ^ 4 / Q) * ((1 - Real.log 2) * Real.log Q) ≥
        8 * (1 - Real.log 2) * (1 + c) * r ^ 2 := by
      have hq : r ^ 4 / 2 ≤ r ^ 4 / Q := div_le_div_of_nonneg_left (by positivity) hQ0 hQ2
      have hlr : 16 * (1 + c) ≤ Real.log Q * r ^ 2 := by
        rwa [div_le_iff₀ (by positivity)] at hlow
      have h1l : 0 ≤ 1 - Real.log 2 := by linarith
      calc 8 * (1 - Real.log 2) * (1 + c) * r ^ 2
          = (r ^ 4 / 2) * ((1 - Real.log 2) * (16 * (1 + c) / r ^ 2)) := by
            field_simp; ring
        _ ≤ (r ^ 4 / Q) * ((1 - Real.log 2) * Real.log Q) := by
            apply mul_le_mul hq _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hlow h1l
    have hB : (1 + c * r ^ 2) * Real.log (1 + Q) ≤ (1 + c) * r ^ 2 * (2 * Real.log 2) := by
      apply mul_le_mul _ hl3 hl1Q (by positivity)
      nlinarith
    have hP : r ^ 2 ≤ (1 + c) * r ^ 2 := by nlinarith
    have e : (1 + c) * r ^ 2 * (2 * Real.log 2) - 8 * (1 - Real.log 2) * (1 + c) * r ^ 2
        = (1 + c) * r ^ 2 * (10 * Real.log 2 - 8) := by ring
    have h' : (1 + c) * r ^ 2 * (10 * Real.log 2 - 8) ≤ (1 + c) * r ^ 2 * (-1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · -- large prices
    have hlQ2 : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ2.le
    have hl3 : Real.log (1 + Q) ≤ 2 * Real.log Q := by
      rw [← Real.log_rpow hQ0]
      exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
    have hrQ : r ^ 3 / Real.exp 1 ≤ r ^ 4 / Q := by
      rw [div_le_div_iff₀ (Real.exp_pos 1) hQ0]
      have : r ^ 3 * Q ≤ r ^ 3 * (Real.exp 1 * r) :=
        mul_le_mul_of_nonneg_left hQup (by positivity)
      nlinarith
    have hbig' : (4 + 2 * c) * r ^ 2 ≤ (1 - Real.log 2) * (r ^ 3 / Real.exp 1) := by
      rw [mul_div_assoc', le_div_iff₀ (Real.exp_pos 1)]
      have := mul_le_mul_of_nonneg_left hbig (show 0 ≤ r ^ 2 by positivity)
      nlinarith
    have h1l : 0 ≤ 1 - Real.log 2 := by linarith
    have hC : (r ^ 4 / Q) * ((1 - Real.log 2) * Real.log Q) ≥
        (4 + 2 * c) * r ^ 2 * Real.log Q := by
      calc (4 + 2 * c) * r ^ 2 * Real.log Q ≤ (1 - Real.log 2) * (r ^ 3 / Real.exp 1) * Real.log Q :=
            mul_le_mul_of_nonneg_right hbig' hlQ
        _ ≤ (1 - Real.log 2) * (r ^ 4 / Q) * Real.log Q := by
            apply mul_le_mul_of_nonneg_right _ hlQ
            exact mul_le_mul_of_nonneg_left hrQ h1l
        _ = (r ^ 4 / Q) * ((1 - Real.log 2) * Real.log Q) := by ring
    have hB : (1 + c * r ^ 2) * Real.log (1 + Q) ≤ (1 + c * r ^ 2) * (2 * Real.log Q) :=
      mul_le_mul_of_nonneg_left hl3 (by positivity)
    nlinarith

/-! ## Costs of words -/

section costs

variable {b : ℕ} {α : Type*} [DecidableEq α] [Fintype α] [Zero α]

/-- The cost `h_w = -s⁻¹ ln P_w`. -/
def hcost (p : Fin b → α → ℝ) (w : Fin b → α) : ℝ := -Real.log (wP p w) / (supp w).card

omit [Fintype α] in
theorem rpow_eq_exp (p : Fin b → α → ℝ) (w : Fin b → α) (hpos : 0 < wP p w)
    (hs : 0 < (supp w).card) (t : ℝ) :
    wP p w ^ (t / (supp w).card) = Real.exp (-(t * hcost p w)) := by
  rw [Real.rpow_def_of_pos hpos, hcost]
  congr 1
  have : (0:ℝ) < (supp w).card := by exact_mod_cast hs
  field_simp

theorem neglog_le {p : Fin b → α → ℝ} (hp : Laws p) (w : Fin b → α)
    (H : ℝ) (hH : 0 ≤ H) (hh : hcost p w ≤ H) : -Real.log (wP p w) ≤ b * H := by
  have hl : 0 ≤ -Real.log (wP p w) := by
    have := Real.log_nonpos (wP_nonneg hp w) (wP_le_one hp w); linarith
  have hsb : ((supp w).card : ℝ) ≤ b := by
    exact_mod_cast (Finset.card_le_univ (supp w)).trans (by simp)
  rcases Nat.eq_zero_or_pos (supp w).card with h0 | hs
  · have : supp w = ∅ := Finset.card_eq_zero.mp h0
    rw [wP, this, Finset.prod_empty, Real.log_one, neg_zero]; positivity
  · have hs' : (0:ℝ) < (supp w).card := by exact_mod_cast hs
    have e : -Real.log (wP p w) = (supp w).card * hcost p w := by
      rw [hcost]; field_simp
    rw [e]
    calc ((supp w).card : ℝ) * hcost p w ≤ (supp w).card * H :=
          mul_le_mul_of_nonneg_left hh hs'.le
      _ ≤ b * H := mul_le_mul_of_nonneg_right hsb hH

/-- Words of cost at most `H` are counted by the binary LP bound (section "Two applications of
the bound"). -/
theorem count_low_cost {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (H : ℝ) (hH : 0 ≤ H)
    (F : Finset (Fin b → α)) (hFC : F ⊆ C) (hF : ∀ w ∈ F, 0 < wP p w ∧ hcost p w ≤ H)
    (l : ℕ) (hl : 1 ≤ l) (hlb : l ≤ b) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 2 * (b * H) / Real.log 2 < t + 1)
    (hgap : (b : ℝ) - 2 * (t + 1 - 2 * (b * H) / Real.log 2) ≤ (1 - δ) * Real.sqrt (l * b)) :
    (F.card : ℝ) ≤ (l + 1) ^ 2 * (l : ℝ) ^ l / δ * (b : ℝ) ^ l * Real.sqrt b :=
  near_binary_card hC hp F hFC (b * H)
    (fun w hw => ⟨(hF w hw).1, neglog_le hp w H hH (hF w hw).2⟩)
    l hl hlb δ hδ hδ1 hK hgap

/-- **Intermediate costs** (section "Summing the remaining weights"): words with
`A/√t < h_w ≤ ln t^{1/4}`, `A = 16(1+c)`, grouped by `⌈t h_w⌉`, contribute at most
`(t ln t^{1/4} + 2) · 7 e b (t+1) e^{-√t}`. Here `r = t^{1/4}`. -/
theorem interm_sum {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (c r : ℝ) (hc : 0 ≤ c) (hr : 1 ≤ r)
    (htr : (t : ℝ) = r ^ 4) (hb : (b : ℝ) ≤ 2 * t + c * r ^ 2)
    (hbig : (4 + 2 * c) * Real.exp 1 ≤ (1 - Real.log 2) * r)
    (F : Finset (Fin b → α)) (hFC : F ⊆ C)
    (hF : ∀ w ∈ F, 0 < wP p w ∧ 0 < (supp w).card ∧ 16 * (1 + c) / r ^ 2 < hcost p w ∧
      hcost p w ≤ Real.log r) :
    ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card)
      ≤ (t * Real.log r + 2) * (7 * Real.exp 1 * b * (t + 1) * Real.exp (-r ^ 2)) := by
  have ht1 : (1:ℝ) ≤ t := by rw [htr]; nlinarith [pow_le_pow_left₀ zero_le_one hr 4]
  have ht0 : (0:ℝ) < t := by linarith
  have hlr : 0 ≤ Real.log r := Real.log_nonneg hr
  set φ : (Fin b → α) → ℕ := fun w => ⌈(t:ℝ) * hcost p w⌉₊ with hφ
  set E := 7 * Real.exp 1 * b * (t + 1) * Real.exp (-r ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := F.image φ)
    (fun w hw => Finset.mem_image_of_mem φ hw)]
  -- the number of grid points
  have himg : ((F.image φ).card : ℝ) ≤ t * Real.log r + 2 := by
    have hsub : F.image φ ⊆ Finset.range (⌈(t:ℝ) * Real.log r⌉₊ + 1) := by
      intro i hi
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (hF w hw).2.2.2 ht0.le)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ (t:ℝ) * Real.log r by positivity)
    have : ((F.image φ).card : ℝ) ≤ ((⌈(t:ℝ) * Real.log r⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  -- one grid point
  have hone : ∀ i ∈ F.image φ, ∑ w ∈ F.filter (fun w => φ w = i),
      wP p w ^ ((t : ℝ) / (supp w).card) ≤ E := by
    intro i hi
    obtain ⟨w0, hw0, hw0i⟩ := Finset.mem_image.mp hi
    set Q := Real.exp (i / t) with hQ
    have hlogQ : Real.log Q = i / t := Real.log_exp _
    -- costs of the words at this grid point
    have hcostF : ∀ w ∈ F.filter (fun w => φ w = i),
        (t:ℝ) * hcost p w ≤ i ∧ (i:ℝ) < t * hcost p w + 1 := by
      intro w hw
      obtain ⟨hwF, hwi⟩ := Finset.mem_filter.mp hw
      have hh0 : 0 ≤ (t:ℝ) * hcost p w := by
        have := (hF w hwF).2.2.1
        have : 0 < hcost p w := lt_of_le_of_lt (by positivity) this
        positivity
      rw [← hwi]
      exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hh0⟩
    have hw0' : w0 ∈ F.filter (fun w => φ w = i) := Finset.mem_filter.mpr ⟨hw0, hw0i⟩
    obtain ⟨hw0a, hw0b⟩ := hcostF w0 hw0'
    obtain ⟨_, hs0, hlo0, hhi0⟩ := hF w0 hw0
    have hQ1 : 1 ≤ Q := by
      rw [hQ]; apply Real.one_le_exp; positivity
    have hlow : 16 * (1 + c) / r ^ 2 ≤ Real.log Q := by
      rw [hlogQ, le_div_iff₀ ht0]
      have : 16 * (1 + c) / r ^ 2 * t ≤ hcost p w0 * t :=
        mul_le_mul_of_nonneg_right hlo0.le ht0.le
      linarith
    have hQup : Q ≤ Real.exp 1 * r := by
      have h1 : (i:ℝ) / t ≤ Real.log r + 1 := by
        rw [div_le_iff₀ ht0]
        have : (t:ℝ) * hcost p w0 ≤ t * Real.log r := mul_le_mul_of_nonneg_left hhi0 ht0.le
        nlinarith
      calc Q ≤ Real.exp (Real.log r + 1) := Real.exp_le_exp.mpr h1
        _ = Real.exp 1 * r := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have hb1 : 1 ≤ b := by
      have := (Finset.card_le_univ (supp w0)).trans (by simp : Fintype.card (Fin b) ≤ b)
      omega
    have : NeZero b := ⟨by omega⟩
    set x : ℝ := (b:ℝ) - t * (1 + 1 / Q) with hx
    set k := ⌈x⌉₊ with hk
    have hQ0 : 0 < Q := by linarith
    have hkb : k < b := by
      have : k ≤ b - 1 := by
        rw [hk, Nat.ceil_le]
        have : (t:ℝ) ≤ t * (1 + 1 / Q) := by
          have : 0 ≤ (t:ℝ) * (1 / Q) := by positivity
          nlinarith
        push_cast [hb1]
        linarith
      omega
    have hkt : ((b:ℝ) - k) * (1 - 1 / (1 + Q)) ≤ t := by
      have h1 : x ≤ k := Nat.le_ceil x
      have e : 1 - 1 / (1 + Q) = Q / (1 + Q) := by field_simp; ring
      rw [e]
      have h2 : (b:ℝ) - k ≤ t * (1 + 1 / Q) := by rw [hx] at h1; linarith
      calc ((b:ℝ) - k) * (Q / (1 + Q)) ≤ t * (1 + 1 / Q) * (Q / (1 + Q)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = t := by field_simp; ring
    have hkr : (k:ℝ) ≤ 1 + c * r ^ 2 + r ^ 4 * (1 - 1 / Q) := by
      have hpos : 0 ≤ 1 + c * r ^ 2 + r ^ 4 * (1 - 1 / Q) := by
        have : 1 / Q ≤ 1 := by rw [div_le_one hQ0]; exact hQ1
        have : 0 ≤ r ^ 4 * (1 - 1 / Q) := mul_nonneg (by positivity) (by linarith)
        positivity
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [hk, Nat.ceil_eq_zero.mpr hx0, Nat.cast_zero]; exact hpos
      · have := Nat.ceil_lt_add_one hx0.le
        rw [← hk] at this
        have : x + 1 ≤ 1 + c * r ^ 2 + r ^ 4 * (1 - 1 / Q) := by
          rw [hx, ← htr]; ring_nf; ring_nf at hb; nlinarith
        linarith
    -- the count at this grid point
    have hcount := window_count hC hp Q hQ1 k hkb hkt (F.filter (fun w => φ w = i))
      ((Finset.filter_subset _ _).trans hFC) (by
        intro w hw
        obtain ⟨hwF, _⟩ := Finset.mem_filter.mp hw
        obtain ⟨hpos, hs, _, _⟩ := hF w hwF
        refine ⟨hpos, ?_⟩
        have hs' : (0:ℝ) < (supp w).card := by exact_mod_cast hs
        have e : -Real.log (wP p w) = (supp w).card * hcost p w := by
          rw [hcost]; field_simp
        rw [e, hlogQ]
        apply mul_le_mul_of_nonneg_left _ hs'.le
        rw [le_div_iff₀ ht0, mul_comm]
        exact (hcostF w hw).1)
    -- each term is at most `e^{1-i}`
    have hterm : ∀ w ∈ F.filter (fun w => φ w = i),
        wP p w ^ ((t : ℝ) / (supp w).card) ≤ Real.exp (1 - i) := by
      intro w hw
      obtain ⟨hwF, _⟩ := Finset.mem_filter.mp hw
      rw [rpow_eq_exp p w (hF w hwF).1 (hF w hwF).2.1]
      exact Real.exp_le_exp.mpr (by linarith [(hcostF w hw).2])
    have hexp := interm_exponent c r Q k hc hr hQ1 hlow hQup hkr hbig
    calc ∑ w ∈ F.filter (fun w => φ w = i), wP p w ^ ((t : ℝ) / (supp w).card)
        ≤ ∑ w ∈ F.filter (fun w => φ w = i), Real.exp (1 - i) := Finset.sum_le_sum hterm
      _ = (F.filter (fun w => φ w = i)).card * Real.exp (1 - i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (7 * b * (t + 1) * (1 + Q) ^ k) * Real.exp (1 - i) :=
          mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
      _ = 7 * Real.exp 1 * b * (t + 1) * Real.exp (k * Real.log (1 + Q) - r ^ 4 * Real.log Q) := by
          rw [hlogQ, ← htr, show (t:ℝ) * (i / t) = i by field_simp,
            show (1 + Q) ^ k = Real.exp (k * Real.log (1 + Q)) by
              rw [← Real.log_pow, Real.exp_log (by positivity)]]
          rw [show Real.exp (1 - i) = Real.exp 1 * Real.exp (-i) by
            rw [← Real.exp_add]; ring_nf]
          rw [show Real.exp (k * Real.log (1 + Q) - i) = Real.exp (k * Real.log (1 + Q))
            * Real.exp (-i) by rw [← Real.exp_add]; ring_nf]
          ring
      _ ≤ E := by
          rw [hE]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
          positivity
  calc ∑ i ∈ F.image φ, ∑ w ∈ F.filter (fun w => φ w = i), wP p w ^ ((t : ℝ) / (supp w).card)
      ≤ ∑ i ∈ F.image φ, E := Finset.sum_le_sum hone
    _ = (F.image φ).card * E := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t * Real.log r + 2) * E := mul_le_mul_of_nonneg_right himg hE0

/-- **High costs** (section "Summing the remaining weights"): if every word has `h_w > H ≥ 0`
and `2t - s ≥ g ≥ 0`, the gap between the two exponents of (eq:proj) gives
`∑ P_w^{t/s} ≤ 2^b e^{-g H}`. -/
theorem high_sum {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (H : ℝ) (hH : 0 ≤ H) (g : ℝ) (hg : 0 ≤ g)
    (F : Finset (Fin b → α)) (hFC : F ⊆ C)
    (hF : ∀ w ∈ F, 0 < wP p w ∧ t < (supp w).card ∧ H < hcost p w ∧
      g ≤ 2 * (t : ℝ) - (supp w).card) :
    ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card) ≤ 2 ^ b * Real.exp (-(g * H)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := supp) (t := F.image supp)
    (fun w hw => Finset.mem_image_of_mem supp hw)]
  have hone : ∀ S ∈ F.image supp, ∑ w ∈ F.filter (fun w => supp w = S),
      wP p w ^ ((t : ℝ) / (supp w).card) ≤ Real.exp (-(g * H)) := by
    intro S hS
    obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hS
    have hst : t < (supp w0).card := (hF w0 hw0).2.1
    have hterm : ∀ w ∈ F.filter (fun w => supp w = supp w0),
        wP p w ^ ((t : ℝ) / (supp w).card)
          ≤ Real.exp (-(g * H)) * wP p w ^ ((((supp w0).card : ℝ) - t) / (supp w0).card) := by
      intro w hw
      obtain ⟨hwF, hws⟩ := Finset.mem_filter.mp hw
      obtain ⟨hpos, hs, hh, hgs⟩ := hF w hwF
      rw [hws] at hgs ⊢
      have hs0 : (0:ℝ) < (supp w0).card := by exact_mod_cast (show 0 < (supp w0).card by omega)
      have e : (t : ℝ) / (supp w0).card
          = (((supp w0).card : ℝ) - t) / (supp w0).card
            + (2 * (t : ℝ) - (supp w0).card) / (supp w0).card := by
        field_simp; ring
      rw [e, Real.rpow_add hpos, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (wP_nonneg hp w) _)
      have hs' : 0 < (supp w).card := by rw [hws]; omega
      have := rpow_eq_exp p w hpos hs' (2 * (t : ℝ) - (supp w0).card)
      rw [hws] at this
      rw [this]
      apply Real.exp_le_exp.mpr
      have hh0 : 0 ≤ hcost p w := le_trans hH hh.le
      have : g * H ≤ (2 * (t : ℝ) - (supp w0).card) * hcost p w :=
        mul_le_mul hgs hh.le hH (le_trans hg hgs)
      linarith
    calc ∑ w ∈ F.filter (fun w => supp w = supp w0), wP p w ^ ((t : ℝ) / (supp w).card)
        ≤ ∑ w ∈ F.filter (fun w => supp w = supp w0),
            Real.exp (-(g * H)) * wP p w ^ ((((supp w0).card : ℝ) - t) / (supp w0).card) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (-(g * H)) * ∑ w ∈ F.filter (fun w => supp w = supp w0),
            wP p w ^ ((((supp w0).card : ℝ) - t) / (supp w0).card) := by rw [Finset.mul_sum]
      _ ≤ Real.exp (-(g * H)) * ∑ w ∈ onS C (supp w0),
            wP p w ^ ((((supp w0).card : ℝ) - t) / (supp w0).card) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            obtain ⟨hwF, hws⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hFC hwF, hws⟩
          · intro w _ _; exact Real.rpow_nonneg (wP_nonneg hp w) _
      _ ≤ Real.exp (-(g * H)) * 1 :=
          mul_le_mul_of_nonneg_left (proj_bound hC hp (supp w0) hst) (Real.exp_pos _).le
      _ = Real.exp (-(g * H)) := mul_one _
  have hcard : ((F.image supp).card : ℝ) ≤ 2 ^ b := by
    have := Finset.card_le_univ (F.image supp)
    rw [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  calc ∑ S ∈ F.image supp, ∑ w ∈ F.filter (fun w => supp w = S),
        wP p w ^ ((t : ℝ) / (supp w).card)
      ≤ ∑ S ∈ F.image supp, Real.exp (-(g * H)) := Finset.sum_le_sum hone
    _ = (F.image supp).card * Real.exp (-(g * H)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ b * Real.exp (-(g * H)) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

end costs

end Leak.Codes
