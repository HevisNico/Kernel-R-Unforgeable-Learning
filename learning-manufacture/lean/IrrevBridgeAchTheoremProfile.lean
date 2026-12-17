import IrrevBridgeDeadlines

/-! # The superposition profile of the attainability

Sections "Several messages with different lifetimes" (equivalent broadcast description,
eq. (region)) and "Packing with a common mask in both tests" of `bridge.tex`, the real-analysis
part: from a rate vector satisfying the recursion (recur) at `θ > 0`, the profile
`β_0 ≤ β_1 ≤ ⋯ ≤ β_L ≤ 1/2` of the superposition code, with strict slack at every pair (deadline,
level). Everything is written with the deficits `d = 1 - h(β)` and the curves
`φ_{p_t} = gerberPhi (ptime p t)`: one flip of rate `p_t` maps the deficit `1 - h(β)` to
`1 - h(p_t * β)`.

* `gerberPhi_strictMonoOn`: `φ_q` is strictly increasing on `[0,1]` for `q < 1/2`.
* `gerberPhi_ptime_sub_le`: the increments of `φ_{p_t}` decrease with `t` (semigroup, monotone and
  `1`-Lipschitz curves): the off-diagonal slack follows from the diagonal one.
* `exists_deficits`: the exact profile, by the intermediate value theorem: with `c_0` and
  `c_i = F_{θ,Δ_i}(c_{i-1}) - ρ_i ≥ 0`, deficits `d_0 = c_0/θ ≥ d_1 ≥ ⋯ ≥ d_L ≥ 0` with
  `c_i = θ φ_{p_{T_i}}(d_i)`, hence `ρ_i = θ [φ_{p_{T_i}}(d_{i-1}) - φ_{p_{T_i}}(d_i)]`.
* `exists_superposition`: the mixed profile with a strictly decreasing sequence (same `d_0`, hence
  the same cost) and the slack `ξ > 0` for all pairs `i ≤ j`, at the per-site rates
  `max(0, ρ_j/θ - δ/2)`. The mixing gives positive slack also at levels of rate zero, in place of
  the paper's removal of zero-rate levels by eq. (semigroup).
-/

noncomputable section

namespace Irrev.Bridge.Ach.Thm

open Real Set Irrev.Cap.Upper Irrev.Bridge

variable {p : ℝ}

/-! ## The curves `φ_{p_t}` -/

theorem ptime_lt_half (hp : p < 1 / 2) (t : ℕ) : ptime p t < 1 / 2 := by
  have : 0 < (1 - 2 * p) ^ t := pow_pos (by linarith) t
  unfold ptime
  linarith

theorem sq_one_sub_two_mul_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : (1 - 2 * q) ^ 2 ≤ 1 := by
  have h := abs_one_sub_two_mul_le hq0 hq1
  rw [← sq_abs]
  nlinarith [abs_nonneg (1 - 2 * q)]

/-- `φ_q` is `1`-Lipschitz. -/
theorem abs_gerberPhi_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : ℝ) :
    |gerberPhi q x - gerberPhi q y| ≤ |x - y| :=
  (gerberPhi_lipschitz hq0 hq1).trans
    (mul_le_of_le_one_left (abs_nonneg _) (sq_one_sub_two_mul_le hq0 hq1))

theorem gerberPhi_continuous {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Continuous (gerberPhi q) := by
  have hL : LipschitzWith 1 (gerberPhi q) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_gerberPhi_sub_le hq0 hq1 a b
  exact hL.continuous

/-- `φ_q` is strictly increasing on `[0,1]` for `0 ≤ q < 1/2`. -/
theorem gerberPhi_strictMonoOn {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1 / 2) :
    StrictMonoOn (gerberPhi q) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [gerberPhi_eq_gBias_abs, gerberPhi_eq_gBias_abs]
  have hr : 0 < |1 - 2 * q| := abs_pos.2 (by linarith)
  have hr1 : |1 - 2 * q| ≤ 1 := abs_one_sub_two_mul_le hq0 (by linarith)
  have hgx := gInv_mem x
  have hgy := gInv_mem y
  have hlt := gInv_lt_of_lt hx hy hxy
  refine gBias_strictMonoOn ⟨mul_nonneg hr.le hgx.1, ?_⟩ ⟨mul_nonneg hr.le hgy.1, ?_⟩
    (mul_lt_mul_of_pos_left hlt hr)
  · nlinarith [hgx.2]
  · nlinarith [hgy.2]

/-- `φ_0` is the identity on `[0,1]`. -/
theorem gerberPhi_zero_left {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) : gerberPhi 0 d = d := by
  unfold gerberPhi
  rw [show bconv 0 (hInv (1 - d)) = hInv (1 - d) by unfold bconv; ring,
    binEntBits_hInv_of_mem (by linarith) (by linarith)]
  ring

/-- **The increments decrease with time**: for `t ≤ t'` and `x ≤ y`,
`φ_{p_{t'}}(y) - φ_{p_{t'}}(x) ≤ φ_{p_t}(y) - φ_{p_t}(x)`, since
`φ_{p_{t'}} = φ_{p_{t'-t}} ∘ φ_{p_t}` and `φ_{p_{t'-t}}` is monotone and `1`-Lipschitz. -/
theorem gerberPhi_ptime_sub_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t t' : ℕ} (ht : t ≤ t') {x y : ℝ}
    (hxy : x ≤ y) :
    gerberPhi (ptime p t') y - gerberPhi (ptime p t') x ≤
      gerberPhi (ptime p t) y - gerberPhi (ptime p t) x := by
  have hm := ptime_mem hp0 hp1 t
  have hm' := ptime_mem hp0 hp1 (t' - t)
  have e : ∀ z, gerberPhi (ptime p t') z =
      gerberPhi (ptime p (t' - t)) (gerberPhi (ptime p t) z) := by
    intro z
    rw [gerberPhi_comp _ _ _ (abs_one_sub_two_mul_le hm.1 hm.2), bconv_ptime,
      Nat.sub_add_cancel ht]
  rw [e, e]
  have hab := gerberPhi_mono hm.1 hm.2 hxy
  exact (gerberPhi_sub_le hm'.1 hm'.2 hab).2.trans
    (mul_le_of_le_one_left (sub_nonneg.2 hab) (sq_one_sub_two_mul_le hm'.1 hm'.2))

/-- `F_{θ,Δ}(θ φ_{p_t}(d)) = θ φ_{p_{t+Δ}}(d)`: eq. (semigroup) for the curves. -/
theorem curveF_gerberPhi (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {θ : ℝ} (hθ : 0 < θ) (Δ t : ℕ) (d : ℝ) :
    curveF p θ Δ (θ * gerberPhi (ptime p t) d) = θ * gerberPhi (ptime p (t + Δ)) d := by
  have hm := ptime_mem hp0 hp1 t
  rw [curveF_of_pos hθ, mul_div_cancel_left₀ _ hθ.ne', min_eq_left (gerberPhi_le_one hm.1 hm.2 _),
    gerberPhi_comp _ _ _ (abs_one_sub_two_mul_le hm.1 hm.2), bconv_ptime, add_comm Δ t]

/-! ## The exact profile -/

/-- Prepend a value to a sequence. -/
def consSeq (a : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | j + 1 => f j

@[simp] theorem consSeq_zero (a : ℝ) (f : ℕ → ℝ) : consSeq a f 0 = a := rfl

@[simp] theorem consSeq_succ (a : ℝ) (f : ℕ → ℝ) (j : ℕ) : consSeq a f (j + 1) = f j := rfl

/-- The exact profile from time `t`, by induction on the deadlines. -/
theorem exists_deficits_aux (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    ∀ (rs : List (ℝ × ℕ)), (∀ y ∈ rs, 0 ≤ y.1) → ∀ (t : ℕ) (d₀ : ℝ), 0 ≤ d₀ → d₀ ≤ 1 →
      RecurOK p θ (θ * gerberPhi (ptime p t) d₀) rs →
      ∃ d : ℕ → ℝ, d 0 = d₀ ∧ (∀ j, 0 ≤ d j ∧ d j ≤ 1) ∧
        (∀ j < rs.length, d (j + 1) ≤ d j) ∧
        ∀ (j : ℕ) (hj : j < rs.length), rs[j].1 ≤ θ *
          (gerberPhi (ptime p (t + ((rs.take (j + 1)).map Prod.snd).sum)) (d j) -
            gerberPhi (ptime p (t + ((rs.take (j + 1)).map Prod.snd).sum)) (d (j + 1)))
  | [], _, _, d₀, h0, h1, _ =>
    ⟨fun _ => d₀, rfl, fun _ => ⟨h0, h1⟩, fun j hj => by simp at hj, fun j hj => by simp at hj⟩
  | y :: L, hr, t, d₀, h0, h1, h => by
    rw [recurOK_cons, curveF_gerberPhi hp0 hp1 hθ] at h
    obtain ⟨hc, hL⟩ := h
    have hy : 0 ≤ y.1 := hr y (by simp)
    have hm := ptime_mem hp0 hp1 (t + y.2)
    set f : ℝ → ℝ := fun x => θ * gerberPhi (ptime p (t + y.2)) x with hf
    have hcont : ContinuousOn f (Icc 0 d₀) :=
      (continuous_const.mul (gerberPhi_continuous hm.1 hm.2)).continuousOn
    have hf0 : f 0 = 0 := by simp [hf, gerberPhi_zero]
    have hmem : θ * gerberPhi (ptime p (t + y.2)) d₀ - y.1 ∈ Icc (f 0) (f d₀) :=
      ⟨by rw [hf0]; exact hc, by simp only [hf]; linarith⟩
    obtain ⟨d₁, ⟨hd₁0, hd₁⟩, hfd₁⟩ := intermediate_value_Icc h0 hcont hmem
    have hL' : RecurOK p θ (θ * gerberPhi (ptime p (t + y.2)) d₁) L := by
      have : f d₁ = θ * gerberPhi (ptime p (t + y.2)) d₁ := rfl
      rw [← this, hfd₁]
      exact hL
    obtain ⟨d', hd'0, hd'm, hd'mono, hd'sl⟩ := exists_deficits_aux hp0 hp1 hθ L
      (fun z hz => hr z (List.mem_cons_of_mem _ hz)) (t + y.2) d₁ hd₁0 (hd₁.trans h1) hL'
    refine ⟨consSeq d₀ d', rfl, ?_, ?_, ?_⟩
    · intro j
      cases j with
      | zero => exact ⟨h0, h1⟩
      | succ j => exact hd'm j
    · intro j hj
      cases j with
      | zero => simpa [hd'0] using hd₁
      | succ j => exact hd'mono j (by simpa using hj)
    · intro j hj
      cases j with
      | zero =>
        have : f d₁ = θ * gerberPhi (ptime p (t + y.2)) d₁ := rfl
        simp only [List.getElem_cons_zero, zero_add, List.take_succ_cons, List.take_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, consSeq_zero,
          consSeq_succ, hd'0]
        rw [mul_sub, ← this, hfd₁]
        linarith
      | succ j =>
        have := hd'sl j (by simpa using hj)
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
          consSeq_succ]
        rwa [← add_assoc]

/-- **The exact profile** (eq. (region)): for `θ > 0`, `0 ≤ c₀ ≤ θ`, nonnegative rates and
(recur) from `c₀`, there are deficits `d_0 = c₀/θ ≥ d_1 ≥ ⋯ ≥ d_L` in `[0,1]` with
`ρ_{j+1} ≤ θ [φ_{p_{T_{j+1}}}(d_j) - φ_{p_{T_{j+1}}}(d_{j+1})]` for every `j < L`. -/
theorem exists_deficits (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {θ c₀ : ℝ} (hθ : 0 < θ) (hc0 : 0 ≤ c₀)
    (hcθ : c₀ ≤ θ) {rs : List (ℝ × ℕ)} (hr : ∀ y ∈ rs, 0 ≤ y.1) (h : RecurOK p θ c₀ rs) :
    ∃ d : ℕ → ℝ, d 0 = c₀ / θ ∧ (∀ j, 0 ≤ d j ∧ d j ≤ 1) ∧
      (∀ j < rs.length, d (j + 1) ≤ d j) ∧
      ∀ (j : ℕ) (hj : j < rs.length), rs[j].1 ≤ θ *
        (gerberPhi (ptime p ((rs.take (j + 1)).map Prod.snd).sum) (d j) -
          gerberPhi (ptime p ((rs.take (j + 1)).map Prod.snd).sum) (d (j + 1))) := by
  have hd0 : 0 ≤ c₀ / θ := div_nonneg hc0 hθ.le
  have hd1 : c₀ / θ ≤ 1 := (div_le_one hθ).2 hcθ
  have e : θ * gerberPhi (ptime p 0) (c₀ / θ) = c₀ := by
    rw [ptime_zero, gerberPhi_zero_left hd0 hd1]
    field_simp
  rw [← e] at h
  obtain ⟨d, h1, h2, h3, h4⟩ := exists_deficits_aux hp0 hp1 hθ rs hr 0 (c₀ / θ) hd0 hd1 h
  refine ⟨d, h1, h2, h3, fun j hj => ?_⟩
  simpa only [zero_add] using h4 j hj

/-! ## Strict slack -/

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le_forall (h : ℕ → ℝ) :
    ∀ n : ℕ, (∀ j < n, 0 < h j) → ∃ ξ > 0, ∀ j < n, ξ ≤ h j
  | 0, _ => ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, hpos => by
    obtain ⟨ξ, hξ, hle⟩ := exists_pos_le_forall h n fun j hj => hpos j (by omega)
    refine ⟨min ξ (h n), lt_min hξ (hpos n (by omega)), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact (min_le_left _ _).trans (hle j hj)
    · exact min_le_right _ _

theorem prefix_sum_mono (rs : List (ℝ × ℕ)) {i j : ℕ} (hij : i ≤ j) :
    ((rs.take i).map Prod.snd).sum ≤ ((rs.take j).map Prod.snd).sum :=
  ((List.take_sublist_take_left hij).map Prod.snd).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The superposition parameters** (eq. (region) with strict slack, Sections "Coding for
several readout times" and "Packing with a common mask in both tests"). For `0 < p < 1/2`,
`θ > 0`, `0 < c₀ ≤ θ`, nonnegative rates `ρ_j` satisfying (recur) at `θ` from `c₀` and `δ > 0`,
there are a profile `0 ≤ β_0 ≤ ⋯ ≤ β_L ≤ 1/2` with
`θ (1 - h(β_0)) = c₀` and a slack `0 < ξ ≤ min(δ/4, 1)` such that the per-site rates
`max(0, ρ_j/θ - δ/2)` satisfy the conditions of the superposition code for every pair `i ≤ j`
(deadline `T_{i+1}`, level `j`):
`max(0, ρ_{j+1}/θ - δ/2) + ξ ≤ h(p_{T_{i+1}} * β_{j+1}) - h(p_{T_{i+1}} * β_j)`. -/
theorem exists_superposition (hp0 : 0 < p) (hp : p < 1 / 2) {θ c₀ δ : ℝ} (hθ : 0 < θ)
    (hc0 : 0 < c₀) (hcθ : c₀ ≤ θ) (hδ : 0 < δ) {rs : List (ℝ × ℕ)} (hr : ∀ y ∈ rs, 0 ≤ y.1)
    (h : RecurOK p θ c₀ rs) :
    ∃ (β : ℕ → ℝ) (ξ : ℝ), 0 ≤ β 0 ∧ (∀ j < rs.length, β j ≤ β (j + 1)) ∧
      β rs.length ≤ 1 / 2 ∧ 0 < ξ ∧ ξ ≤ δ / 4 ∧ ξ ≤ 1 ∧ θ * (1 - binEntBits (β 0)) = c₀ ∧
      ∀ (i j : ℕ) (hj : j < rs.length), i ≤ j →
        max 0 (rs[j].1 / θ - δ / 2) + ξ ≤
          binEntBits (bconv (ptime p ((rs.take (i + 1)).map Prod.snd).sum) (β (j + 1))) -
            binEntBits (bconv (ptime p ((rs.take (i + 1)).map Prod.snd).sum) (β j)) := by
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨d, hd0, hdm, hdmono, hdsl⟩ := exists_deficits hp0.le hp1 hθ hc0.le hcθ hr h
  set d₀ := c₀ / θ with hd₀def
  have hd₀ : 0 < d₀ := div_pos hc0 hθ
  have hd₀1 : d₀ ≤ 1 := (div_le_one hθ).2 hcθ
  -- the mixing weight
  set lam := min (δ / 8) (1 / 2) with hlam
  have hl0 : 0 < lam := lt_min (by linarith) (by norm_num)
  have hl1 : lam ≤ 1 / 2 := min_le_right _ _
  have hl8 : lam ≤ δ / 8 := min_le_left _ _
  -- the mixed deficits
  set e : ℕ → ℝ := fun j => (1 - lam) * d j + lam * (d₀ / 2 ^ j) with he
  have hw : ∀ j : ℕ, 0 < d₀ / 2 ^ j ∧ d₀ / 2 ^ j ≤ 1 := fun j =>
    ⟨by positivity, (div_le_self hd₀.le (one_le_pow₀ (by norm_num))).trans hd₀1⟩
  have he0 : e 0 = d₀ := by simp [he, hd0]; ring
  have hem : ∀ j, 0 ≤ e j ∧ e j ≤ 1 := by
    intro j
    have := hdm j
    have := hw j
    simp only [he]
    constructor <;> nlinarith
  have hemono : ∀ j < rs.length, e (j + 1) < e j := by
    intro j hj
    have h1 := hdmono j hj
    have h2 : d₀ / 2 ^ (j + 1) < d₀ / 2 ^ j := by
      rw [pow_succ]
      have := hw j
      rw [← div_div]
      linarith [half_lt_self this.1]
    simp only [he]
    nlinarith
  have hed : ∀ j, |e j - d j| ≤ lam := by
    intro j
    have h1 := hdm j
    have h2 := hw j
    have : e j - d j = lam * (d₀ / 2 ^ j - d j) := by simp only [he]; ring
    rw [this, abs_mul, abs_of_pos hl0]
    refine mul_le_of_le_one_right hl0.le ?_
    rw [abs_le]
    constructor <;> linarith
  -- the profile
  set β : ℕ → ℝ := fun j => hInv (1 - e j) with hβ
  have hβG : ∀ (t : ℕ) (j : ℕ), binEntBits (bconv (ptime p t) (β j)) =
      1 - gerberPhi (ptime p t) (e j) := by
    intro t j
    simp only [hβ, gerberPhi]
    ring
  -- the diagonal slack is strictly larger than the per-site rate
  set T : ℕ → ℕ := fun k => ((rs.take k).map Prod.snd).sum with hT
  set slack : ℕ → ℕ → ℝ := fun t j =>
    gerberPhi (ptime p t) (e j) - gerberPhi (ptime p t) (e (j + 1)) with hslack
  have hdiag : ∀ (j : ℕ) (hj : j < rs.length),
      max 0 (rs[j].1 / θ - δ / 2) < slack (T (j + 1)) j := by
    intro j hj
    set q := ptime p (T (j + 1))
    have hq := ptime_mem hp0.le hp1 (T (j + 1))
    have hq2 := ptime_lt_half hp (T (j + 1))
    have h1 : rs[j].1 / θ ≤ gerberPhi q (d j) - gerberPhi q (d (j + 1)) := by
      rw [div_le_iff₀ hθ, mul_comm]
      exact hdsl j hj
    have h2 := abs_le.1 ((abs_gerberPhi_sub_le hq.1 hq.2 (e j) (d j)).trans (hed j))
    have h3 := abs_le.1 ((abs_gerberPhi_sub_le hq.1 hq.2 (e (j + 1)) (d (j + 1))).trans
      (hed (j + 1)))
    have h4 : 0 < slack (T (j + 1)) j := by
      simp only [hslack]
      have := gerberPhi_strictMonoOn hq.1 hq2 ⟨(hem (j + 1)).1, (hem (j + 1)).2⟩
        ⟨(hem j).1, (hem j).2⟩ (hemono j hj)
      linarith
    refine max_lt h4 ?_
    simp only [hslack]
    linarith [h2.1, h2.2, h3.1, h3.2]
  set hgap : ℕ → ℝ := fun j => if hj : j < rs.length then
    slack (T (j + 1)) j - max 0 (rs[j].1 / θ - δ / 2) else 1 with hhgap
  obtain ⟨ξ₁, hξ₁, hξ₁le⟩ := exists_pos_le_forall hgap rs.length fun j hj => by
    simp only [hhgap, dite_eq_left hj]
    linarith [hdiag j hj]
  refine ⟨β, min ξ₁ (min (δ / 4) 1), (hInv_mem _).1, fun j hj => hInv_mono (by
    linarith [hemono j hj]), (hInv_mem _).2, lt_min hξ₁ (lt_min (by linarith) one_pos),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    ?_, ?_⟩
  · have : binEntBits (β 0) = 1 - d₀ := by
      simp only [hβ]
      rw [he0, binEntBits_hInv_of_mem (by linarith) (by linarith)]
    rw [this, hd₀def]
    field_simp
    ring
  · intro i j hj hij
    have hξ := hξ₁le j hj
    simp only [hhgap, dite_eq_left hj] at hξ
    have hoff := gerberPhi_ptime_sub_le (p := p) hp0.le hp1 (prefix_sum_mono rs
      (Nat.succ_le_succ hij)) (hemono j hj).le
    rw [hβG, hβG]
    have : min ξ₁ (min (δ / 4) 1) ≤ ξ₁ := min_le_left _ _
    simp only [hslack, hT] at hξ
    linarith
