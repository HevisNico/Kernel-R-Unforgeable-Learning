import IrrevShareEdgeMaps

/-!
# Two comparisons for an edgeless graph: `σ ≤ Γ min(r̄, 1 - r̄) ≤ Γ/2`

"When does shared randomness change what a graph can hide?", Theorem 10 (last row) and the
section "Two comparisons for an edgeless graph":

> The last upper bound holds on every finite edgeless graph even without observation constraints
> or a budget.
>
> Write `W, X, Y` for consecutive stationary frames and `F₋, F` for the respective random maps
> before the final noise. [...] For either `G' = F` or `G' = F₋` we have
> `n σ ≤ E log K_X^F(Y) - E log K_Y^{G'}(X) = ℓ ∑_i (Pr{X_i ≠ G'_i(Y_i)} - p)`. (lifts)

The proof here is elementary (finite sums):
* `G' = F`: the log-sum inequality over the maps, for every pair `(x, y)`, bounds
  `P(y|x) log(P(y|x)/P(x|y))` by the average of `log(K^g(y|x)/K^g(x|y))` under the law of `F`
  given `(x, y)` (`sum_jointLaw_logb_le_next`). This is `I(F; X, Y) = I(F; Y | X)`.
* `G' = F₋`: Jensen over the law of `F₋` given `X` bounds the reverse likelihood below
  (`le_sum_jointLaw_logb_swap`), and Gibbs' inequality on the pair `(X, F, Y)` bounds the forward
  one above (`sum_jointLaw_logb_le_fwd`); the two information terms are the same,
  `I(F₋; X) = I(F; Y)` (`sum_jointLaw_logb_le_prev`).
* Each comparison is a sum over sites of the one-site quantities of `IrrevShareEdgeSite`
  (`sum_pairExp_site`, `sum_tripleExp_site`), bounded by `r_i (1/2 - p)` and
  `(1 - r_i)(1/2 - p)`.

## Main results
* `timeAsymmetry_mix_le`: for `0 < p ≤ 1/2`, every law `ρ` on fields of maps and every stationary
  law `π`, `σ ≤ Γ min(r̄, 1 - r̄)`; `timeAsymmetry_mix_le_half`: `σ ≤ Γ / 2`.
* `timeAsymmetry_le_of_isSharedSystem_bot`, `timeAsymmetry_le_half_of_isSharedSystem_bot`: the
  same for every shared system on the edgeless graph (any range, any budget, no observation
  constraint); `asymSh_bot_le`, `asymCoinSh_bot_le`.
* `isSharedSystem_halfReset`, `meanReset_halfReset`: independent sites that keep their bit with
  probability `1/2` and otherwise reset it to a fair constant form a shared system on every
  edgeless graph, with uniform stationary law and `r̄ = 1/2` (the hypotheses are satisfiable).
-/

noncomputable section

namespace Irrev.Share.Edge

open Finset Irrev Irrev.Cap Irrev.Cap.Upper

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Gibbs' inequality and the log-sum inequality -/

/-- `a log₂ (q / a) ≤ (q - a) / ln 2`. -/
theorem mul_logb_div_le {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (haq : 0 < a → 0 < q) :
    a * Real.logb 2 (q / a) ≤ (q - a) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases ha.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, sub_zero]
    exact div_nonneg hq hlog2.le
  · have hq' := haq h
    unfold Real.logb
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlog2]
    have := Real.log_le_sub_one_of_pos (div_pos hq' h)
    calc a * Real.log (q / a) ≤ a * (q / a - 1) := mul_le_mul_of_nonneg_left this h.le
      _ = q - a := by field_simp

/-- The log-sum inequality: `∑ a log₂ (b / a) ≤ A log₂ (B / A)`. -/
theorem sum_mul_logb_div_le_mul {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, 0 < a i → 0 < b i) (hA : 0 < ∑ i, a i)
    (hB : 0 < ∑ i, b i) :
    ∑ i, a i * Real.logb 2 (b i / a i) ≤
      (∑ i, a i) * Real.logb 2 ((∑ i, b i) / ∑ i, a i) := by
  set A := ∑ i, a i
  set B := ∑ i, b i
  have hc : 0 < A / B := div_pos hA hB
  have hpt : ∀ i, a i * Real.logb 2 (A / B * b i / a i) =
      a i * Real.logb 2 (b i / a i) + a i * Real.logb 2 (A / B) := by
    intro i
    rcases (ha i).eq_or_lt with h | h
    · rw [← h]; ring
    · have hbi := hab i h
      rw [mul_div_assoc, Real.logb_mul hc.ne' (div_pos hbi h).ne']
      ring
  have hsum : ∑ i, a i * Real.logb 2 (A / B * b i / a i) ≤ 0 := by
    calc ∑ i, a i * Real.logb 2 (A / B * b i / a i)
        ≤ ∑ i, (A / B * b i - a i) / Real.log 2 := sum_le_sum fun i _ =>
          mul_logb_div_le (ha i) (mul_nonneg hc.le (hb i)) fun h => mul_pos hc (hab i h)
      _ = 0 := by
          rw [← sum_div, sum_sub_distrib, ← mul_sum]
          simp only [A, B]
          rw [div_mul_cancel₀ _ hB.ne', sub_self, zero_div]
  rw [sum_congr rfl fun i _ => hpt i, sum_add_distrib, ← sum_mul] at hsum
  have e : Real.logb 2 (B / A) = -Real.logb 2 (A / B) := by
    rw [← Real.logb_inv, inv_div]
  rw [e]
  linarith

/-! ## Expectations on two and three frames, site by site -/

variable {p : ℝ} {ρ : (V → Bool → Bool) → ℝ} {π : Config V → ℝ}

/-- Pulling a sum over sites out of an average. -/
theorem sum_mul_sum_comm {α ι : Type*} [Fintype α] [Fintype ι] (μ : α → ℝ) (f : ι → α → ℝ) :
    ∑ a, μ a * ∑ i, f i a = ∑ i, ∑ a, μ a * f i a := by
  simp only [mul_sum]
  exact sum_comm

/-- On the pair `(X, F, Y)` a function of the site `i` is computed from the site laws. -/
theorem sum_pairExp_site (ρ : (V → Bool → Bool) → ℝ) (π : Config V → ℝ) (p : ℝ) (i : V)
    (Φ : (Bool → Bool) → Bool → Bool → ℝ) :
    ∑ x, π x * ∑ g, ρ g * ∑ y, mapKernel p g x y * Φ (g i) (x i) (y i) =
      pairSite (siteMapLaw ρ i) (siteLaw π i) p Φ := by
  have h1 : ∀ (x : Config V) (g : V → Bool → Bool),
      ∑ y, mapKernel p g x y * Φ (g i) (x i) (y i) =
        ∑ c, flipProb p (xor (g i (x i)) c) * Φ (g i) (x i) c :=
    fun x g => sum_flipLaw_site p (fun v => g v (x v)) i (Φ (g i) (x i))
  simp only [h1]
  have h2 : ∀ x : Config V, ∑ g, ρ g * ∑ c, flipProb p (xor (g i (x i)) c) * Φ (g i) (x i) c =
      ∑ h, siteMapLaw ρ i h * ∑ c, flipProb p (xor (h (x i)) c) * Φ h (x i) c := fun x =>
    sum_mul_comp ρ (fun g => g i) (fun h => ∑ c, flipProb p (xor (h (x i)) c) * Φ h (x i) c)
  simp only [h2]
  exact sum_mul_comp π (fun x => x i)
    (fun a => ∑ h, siteMapLaw ρ i h * ∑ c, flipProb p (xor (h a) c) * Φ h a c)

/-- On three frames `(W, F₋, X, Y)` a function of the site `i` is computed from the site laws. -/
theorem sum_tripleExp_site (ρ : (V → Bool → Bool) → ℝ) (π : Config V → ℝ) (p : ℝ) (i : V)
    (Θ : (Bool → Bool) → Bool → Bool → ℝ) :
    ∑ w, π w * ∑ g, ρ g * ∑ x, mapKernel p g w x *
      ∑ y, mixKernel ρ p x y * Θ (g i) (x i) (y i) =
      tripleSite (siteMapLaw ρ i) (siteLaw π i) p Θ := by
  have h1 : ∀ (g : V → Bool → Bool) (x : Config V),
      ∑ y, mixKernel ρ p x y * Θ (g i) (x i) (y i) =
        ∑ c, siteKernel (siteMapLaw ρ i) p (x i) c * Θ (g i) (x i) c :=
    fun g x => sum_mixKernel_site ρ p x i (Θ (g i) (x i))
  simp only [h1]
  exact sum_pairExp_site ρ π p i
    (fun h _ b => ∑ c, siteKernel (siteMapLaw ρ i) p b c * Θ h b c)

omit [DecidableEq V] in
/-- The log-likelihood of a fixed field of maps is a sum over sites. -/
theorem logb_mapKernel (hp0 : 0 < p) (hp1 : p < 1) (g : V → Bool → Bool) (x y : Config V) :
    Real.logb 2 (mapKernel p g x y) = ∑ i, Real.logb 2 (flipProb p (xor (g i (x i)) (y i))) :=
  Real.logb_prod _ _ fun _ _ => (flipProb_pos hp0 hp1 _).ne'

/-! ## The first comparison: scoring with the map that produced `Y` -/

/-- The log-sum inequality over the maps at a pair `(x, y)`. -/
theorem mul_logb_mix_sub_le (hp0 : 0 < p) (hp1 : p < 1) (hρ : IsLaw ρ) (x y : Config V) :
    mixKernel ρ p x y * (Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mixKernel ρ p y x)) ≤
      ∑ g, ρ g * (mapKernel p g x y *
        (Real.logb 2 (mapKernel p g x y) - Real.logb 2 (mapKernel p g y x))) := by
  have hK := mapKernel_pos (V := V) hp0 hp1
  have hP := mixKernel_pos hρ hp0 hp1
  have hA : 0 < ∑ g, ρ g * mapKernel p g x y := hP x y
  have hB : 0 < ∑ g, ρ g * mapKernel p g y x := hP y x
  have h := sum_mul_logb_div_le_mul (fun g => ρ g * mapKernel p g x y)
    (fun g => ρ g * mapKernel p g y x) (fun g => mul_nonneg (hρ.nonneg g) (hK g x y).le)
    (fun g => mul_nonneg (hρ.nonneg g) (hK g y x).le)
    (fun g hg => mul_pos ((pos_iff_pos_of_mul_pos hg).2 (hK g x y)) (hK g y x)) hA hB
  have hterm : ∀ g, ρ g * mapKernel p g x y *
      Real.logb 2 (ρ g * mapKernel p g y x / (ρ g * mapKernel p g x y)) =
      -(ρ g * (mapKernel p g x y *
        (Real.logb 2 (mapKernel p g x y) - Real.logb 2 (mapKernel p g y x)))) := by
    intro g
    rcases (hρ.nonneg g).eq_or_lt with h0 | h0
    · rw [← h0]; ring
    · rw [mul_div_mul_left _ _ h0.ne', Real.logb_div (hK g y x).ne' (hK g x y).ne']
      ring
  simp only [hterm, sum_neg_distrib] at h
  rw [Real.logb_div hB.ne' hA.ne'] at h
  have e1 : mixKernel ρ p x y = ∑ g, ρ g * mapKernel p g x y := rfl
  have e2 : mixKernel ρ p y x = ∑ g, ρ g * mapKernel p g y x := rfl
  rw [e1, e2]
  linarith

/-- (lifts) with `G' = F`: `n σ ≤ ℓ ∑_i (Pr{X_i ≠ F_i(Y_i)} - Pr{Y_i ≠ F_i(X_i)})`. -/
theorem sum_jointLaw_logb_le_next (hp0 : 0 < p) (hp1 : p < 1) (hρ : IsLaw ρ)
    (hπ : IsStationary (mixKernel ρ p) π) :
    ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y *
      (Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mixKernel ρ p y x)) ≤
      logOdds p * ∑ i, excessNext (siteMapLaw ρ i) (siteLaw π i) p := by
  have hpt := mul_logb_mix_sub_le hp0 hp1 hρ
  calc ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y *
        (Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mixKernel ρ p y x))
      = ∑ x, π x * ∑ y, mixKernel ρ p x y *
          (Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mixKernel ρ p y x)) := by
        simp only [jointLaw, mul_sum, mul_assoc]
    _ ≤ ∑ x, π x * ∑ y, ∑ g, ρ g * (mapKernel p g x y *
          (Real.logb 2 (mapKernel p g x y) - Real.logb 2 (mapKernel p g y x))) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hpt x y)
          (hπ.isLaw.nonneg x)
    _ = ∑ x, π x * ∑ g, ρ g * ∑ y, mapKernel p g x y *
          ∑ i, (Real.logb 2 (flipProb p (xor (g i (x i)) (y i))) -
            Real.logb 2 (flipProb p (xor (g i (y i)) (x i)))) := by
        refine sum_congr rfl fun x _ => ?_
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun g _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [logb_mapKernel hp0 hp1, logb_mapKernel hp0 hp1, ← sum_sub_distrib]
    _ = ∑ i, ∑ x, π x * ∑ g, ρ g * ∑ y, mapKernel p g x y *
          (Real.logb 2 (flipProb p (xor (g i (x i)) (y i))) -
            Real.logb 2 (flipProb p (xor (g i (y i)) (x i)))) := by
        simp only [sum_mul_sum_comm]
    _ = ∑ i, pairSite (siteMapLaw ρ i) (siteLaw π i) p (fun h a c =>
          Real.logb 2 (flipProb p (xor (h a) c)) - Real.logb 2 (flipProb p (xor (h c) a))) :=
        sum_congr rfl fun i _ => sum_pairExp_site ρ π p i (fun h a c =>
          Real.logb 2 (flipProb p (xor (h a) c)) - Real.logb 2 (flipProb p (xor (h c) a)))
    _ = logOdds p * ∑ i, excessNext (siteMapLaw ρ i) (siteLaw π i) p := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => pairSite_logb_sub _ _ hp0 hp1

/-! ## The second comparison: scoring with the map that produced `X` -/

/-- The law of `X` given `F₋ = g`: `μ_g(x) = ∑_w π(w) K^g(x | w)`. -/
def prevLaw (π : Config V → ℝ) (p : ℝ) (g : V → Bool → Bool) (x : Config V) : ℝ :=
  ∑ w, π w * mapKernel p g w x

/-- `I(F₋; X) = I(F; Y)` in bits: `∑_g ρ(g) ∑_x μ_g(x) log₂ (μ_g(x) / π(x))`. -/
def mapInfo (ρ : (V → Bool → Bool) → ℝ) (π : Config V → ℝ) (p : ℝ) : ℝ :=
  ∑ g, ρ g * ∑ x, prevLaw π p g x * (Real.logb 2 (prevLaw π p g x) - Real.logb 2 (π x))

theorem prevLaw_pos (hp0 : 0 < p) (hp1 : p < 1) (hπ : IsLaw π) (g : V → Bool → Bool)
    (x : Config V) : 0 < prevLaw π p g x := by
  obtain ⟨w, hw⟩ := exists_pos_of_isLaw hπ
  exact sum_pos' (fun w' _ => mul_nonneg (hπ.nonneg w') (mapKernel_pos hp0 hp1 g w' x).le)
    ⟨w, mem_univ w, mul_pos hw (mapKernel_pos hp0 hp1 g w x)⟩

theorem sum_prevLaw (hπ : IsLaw π) (g : V → Bool → Bool) : ∑ x, prevLaw π p g x = 1 := by
  unfold prevLaw
  rw [sum_comm]
  simp only [← mul_sum, sum_mapKernel, mul_one]
  exact hπ.sum_eq_one

/-- Averaging the law of `X` given `F₋` over `F₋` gives back `π` (stationarity). -/
theorem sum_mul_prevLaw (hπ : IsStationary (mixKernel ρ p) π) (x : Config V) :
    ∑ g, ρ g * prevLaw π p g x = π x := by
  unfold prevLaw
  simp only [mul_sum]
  rw [sum_comm, ← hπ.invariant x]
  refine sum_congr rfl fun w _ => ?_
  unfold mixKernel
  rw [mul_sum]
  exact sum_congr rfl fun g _ => by ring

/-- Jensen over the law of `F₋` given `X = x`:
`E[log₂ K^{F₋}(x | y) + log₂ π(x) - log₂ μ_{F₋}(x) | X = x] ≤ log₂ P(x | y)`. -/
theorem sum_prevLaw_logb_le (hp0 : 0 < p) (hp1 : p < 1) (hρ : IsLaw ρ)
    (hπ : IsStationary (mixKernel ρ p) π) (x y : Config V) :
    ∑ g, ρ g * (prevLaw π p g x * (Real.logb 2 (mapKernel p g y x) + Real.logb 2 (π x) -
      Real.logb 2 (prevLaw π p g x))) ≤ π x * Real.logb 2 (mixKernel ρ p y x) := by
  have hK := mapKernel_pos (V := V) hp0 hp1
  have hP := mixKernel_pos hρ hp0 hp1
  have hπx : 0 < π x := Positive.stationary_pos hπ hP x
  have hμ := prevLaw_pos hp0 hp1 hπ.isLaw
  have hsa : ∑ g, ρ g * prevLaw π p g x = π x := sum_mul_prevLaw hπ x
  have hsb : ∑ g, ρ g * (mapKernel p g y x * π x) = mixKernel ρ p y x * π x := by
    unfold mixKernel
    rw [sum_mul]
    exact sum_congr rfl fun g _ => by ring
  have h := sum_mul_logb_div_le_mul (fun g => ρ g * prevLaw π p g x)
    (fun g => ρ g * (mapKernel p g y x * π x))
    (fun g => mul_nonneg (hρ.nonneg g) (hμ g x).le)
    (fun g => mul_nonneg (hρ.nonneg g) (mul_pos (hK g y x) hπx).le)
    (fun g hg => mul_pos ((pos_iff_pos_of_mul_pos hg).2 (hμ g x)) (mul_pos (hK g y x) hπx))
    (by rw [hsa]; exact hπx) (by rw [hsb]; exact mul_pos (hP y x) hπx)
  beta_reduce at h
  rw [hsa, hsb, mul_div_assoc, div_self hπx.ne', mul_one] at h
  refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) h
  rcases (hρ.nonneg g).eq_or_lt with h0 | h0
  · rw [← h0]; ring
  · rw [mul_div_mul_left _ _ h0.ne', Real.logb_div (mul_pos (hK g y x) hπx).ne' (hμ g x).ne',
      Real.logb_mul (hK g y x).ne' hπx.ne']
    ring

/-- The reverse likelihood, from below: `E log₂ P_Y(X) ≥ E log₂ K^{F₋}_Y(X) - I(F₋; X)`. -/
theorem le_sum_jointLaw_logb_swap (hp0 : 0 < p) (hp1 : p < 1) (hρ : IsLaw ρ)
    (hπ : IsStationary (mixKernel ρ p) π) :
    ∑ w, π w * ∑ g, ρ g * ∑ x, mapKernel p g w x *
      ∑ y, mixKernel ρ p x y * Real.logb 2 (mapKernel p g y x) - mapInfo ρ π p ≤
      ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y * Real.logb 2 (mixKernel ρ p y x) := by
  set Z : (V → Bool → Bool) → Config V → ℝ :=
    fun g x => ∑ y, mixKernel ρ p x y * Real.logb 2 (mapKernel p g y x)
  set c : (V → Bool → Bool) → Config V → ℝ :=
    fun g x => Real.logb 2 (prevLaw π p g x) - Real.logb 2 (π x)
  have hA1 : ∀ x, ∑ y, mixKernel ρ p x y * ∑ g, ρ g * (prevLaw π p g x *
      (Real.logb 2 (mapKernel p g y x) + Real.logb 2 (π x) - Real.logb 2 (prevLaw π p g x))) =
      ∑ g, ρ g * (prevLaw π p g x * Z g x) - ∑ g, ρ g * (prevLaw π p g x * c g x) := by
    intro x
    have hs := sum_mixKernel (p := p) hρ x
    rw [← sum_sub_distrib]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    have e : ∀ y, mixKernel ρ p x y * (ρ g * (prevLaw π p g x * (Real.logb 2 (mapKernel p g y x) +
        Real.logb 2 (π x) - Real.logb 2 (prevLaw π p g x)))) =
        ρ g * (prevLaw π p g x * (mixKernel ρ p x y * Real.logb 2 (mapKernel p g y x))) -
          mixKernel ρ p x y * (ρ g * (prevLaw π p g x * c g x)) := by
      intro y; simp only [c]; ring
    rw [sum_congr rfl fun y _ => e y, sum_sub_distrib, ← sum_mul, hs, one_mul]
    simp only [Z, mul_sum]
  have hA2 : ∑ x, ∑ g, ρ g * (prevLaw π p g x * Z g x) =
      ∑ w, π w * ∑ g, ρ g * ∑ x, mapKernel p g w x * Z g x := by
    have e : ∀ x g, ρ g * (prevLaw π p g x * Z g x) =
        ∑ w, π w * (ρ g * (mapKernel p g w x * Z g x)) := by
      intro x g
      unfold prevLaw
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun w _ => by ring
    simp only [e]
    rw [sum_comm]
    simp only [mul_sum]
    rw [sum_congr rfl fun g _ => sum_comm, sum_comm]
  have hA3 : ∑ x, ∑ g, ρ g * (prevLaw π p g x * c g x) = mapInfo ρ π p := by
    unfold mapInfo
    rw [sum_comm]
    simp only [mul_sum, c]
  calc ∑ w, π w * ∑ g, ρ g * ∑ x, mapKernel p g w x *
        ∑ y, mixKernel ρ p x y * Real.logb 2 (mapKernel p g y x) - mapInfo ρ π p
      = ∑ x, ∑ y, mixKernel ρ p x y * ∑ g, ρ g * (prevLaw π p g x *
          (Real.logb 2 (mapKernel p g y x) + Real.logb 2 (π x) -
            Real.logb 2 (prevLaw π p g x))) := by
        simp only [hA1, sum_sub_distrib, hA2, hA3, Z]
    _ ≤ ∑ x, ∑ y, mixKernel ρ p x y * (π x * Real.logb 2 (mixKernel ρ p y x)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (sum_prevLaw_logb_le hp0 hp1 hρ hπ x y) (mixKernel_nonneg hρ hp0.le hp1.le x y)
    _ = ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y * Real.logb 2 (mixKernel ρ p y x) := by
        unfold jointLaw
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- The forward likelihood, from above: `E log₂ P_X(Y) + I(F; Y) ≤ E log₂ K^F_X(Y)`. This is
Gibbs' inequality on the pair `(X, F, Y)`, i.e. `I(F; X | Y) ≥ 0`. -/
theorem sum_jointLaw_logb_le_fwd (hp0 : 0 < p) (hp1 : p < 1) (hρ : IsLaw ρ)
    (hπ : IsStationary (mixKernel ρ p) π) :
    ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y * Real.logb 2 (mixKernel ρ p x y) +
      mapInfo ρ π p ≤
      ∑ x, π x * ∑ g, ρ g * ∑ y, mapKernel p g x y * Real.logb 2 (mapKernel p g x y) := by
  have hK := mapKernel_pos (V := V) hp0 hp1
  have hP := mixKernel_pos hρ hp0 hp1
  have hπp : ∀ x, 0 < π x := Positive.stationary_pos hπ hP
  have hμ := prevLaw_pos hp0 hp1 hπ.isLaw
  set a : Config V → (V → Bool → Bool) → Config V → ℝ :=
    fun x g y => π x * (ρ g * mapKernel p g x y)
  set q : Config V → (V → Bool → Bool) → Config V → ℝ :=
    fun x g y => ρ g * prevLaw π p g y * (π x * mixKernel ρ p x y) / π y
  have hpt : ∀ x g y, a x g y * (Real.logb 2 (prevLaw π p g y) - Real.logb 2 (π y) +
      Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mapKernel p g x y)) ≤
      (q x g y - a x g y) / Real.log 2 := by
    intro x g y
    have ha : 0 ≤ a x g y :=
      mul_nonneg (hπp x).le (mul_nonneg (hρ.nonneg g) (hK g x y).le)
    have hq : 0 ≤ q x g y := div_nonneg (mul_nonneg (mul_nonneg (hρ.nonneg g) (hμ g y).le)
      (mul_pos (hπp x) (hP x y)).le) (hπp y).le
    rcases (hρ.nonneg g).eq_or_lt with h0 | h0
    · have : a x g y = 0 := by simp only [a, ← h0]; ring
      rw [this, zero_mul, sub_zero]
      exact div_nonneg hq (Real.log_pos (by norm_num)).le
    · have hapos : 0 < a x g y := mul_pos (hπp x) (mul_pos h0 (hK g x y))
      have hqpos : 0 < q x g y := div_pos (mul_pos (mul_pos h0 (hμ g y))
        (mul_pos (hπp x) (hP x y))) (hπp y)
      have h := mul_logb_div_le ha hq fun _ => hqpos
      have e : q x g y / a x g y =
          prevLaw π p g y * mixKernel ρ p x y / (π y * mapKernel p g x y) := by
        have h1 := (hπp x).ne'
        have h2 := (hπp y).ne'
        have h3 := (hK g x y).ne'
        have h4 := h0.ne'
        simp only [q, a]
        field_simp
      rw [e, Real.logb_div (mul_pos (hμ g y) (hP x y)).ne' (mul_pos (hπp y) (hK g x y)).ne',
        Real.logb_mul (hμ g y).ne' (hP x y).ne', Real.logb_mul (hπp y).ne' (hK g x y).ne'] at h
      linarith
  have hsa : ∑ x, ∑ g, ∑ y, a x g y = 1 := by
    simp only [a, ← mul_sum, sum_mapKernel, mul_one, hρ.sum_eq_one, hπ.isLaw.sum_eq_one]
  have hsq : ∑ x, ∑ g, ∑ y, q x g y = 1 := by
    rw [sum_comm]
    rw [sum_congr rfl fun g _ => sum_comm]
    have e : ∀ g y, ∑ x, q x g y = ρ g * prevLaw π p g y := by
      intro g y
      simp only [q]
      rw [← sum_div, ← mul_sum, hπ.invariant y, mul_div_assoc, div_self (hπp y).ne', mul_one]
    simp only [e, ← mul_sum, sum_prevLaw hπ.isLaw, mul_one, hρ.sum_eq_one]
  have hle : ∑ x, ∑ g, ∑ y, a x g y * (Real.logb 2 (prevLaw π p g y) - Real.logb 2 (π y) +
      Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mapKernel p g x y)) ≤ 0 := by
    calc _ ≤ ∑ x, ∑ g, ∑ y, (q x g y - a x g y) / Real.log 2 :=
          sum_le_sum fun x _ => sum_le_sum fun g _ => sum_le_sum fun y _ => hpt x g y
      _ = 0 := by
          simp only [← sum_div, sum_sub_distrib, hsa, hsq, sub_self, zero_div]
  have hT1 : ∑ x, ∑ g, ∑ y, a x g y * (Real.logb 2 (prevLaw π p g y) - Real.logb 2 (π y)) =
      mapInfo ρ π p := by
    rw [sum_comm]
    rw [sum_congr rfl fun g _ => sum_comm]
    unfold mapInfo
    refine sum_congr rfl fun g _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [a, prevLaw, sum_mul, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hT2 : ∑ x, ∑ g, ∑ y, a x g y * Real.logb 2 (mixKernel ρ p x y) =
      ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y * Real.logb 2 (mixKernel ρ p x y) := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [a, jointLaw, mixKernel, mul_sum, sum_mul]
  have hT3 : ∑ x, ∑ g, ∑ y, a x g y * Real.logb 2 (mapKernel p g x y) =
      ∑ x, π x * ∑ g, ρ g * ∑ y, mapKernel p g x y * Real.logb 2 (mapKernel p g x y) := by
    simp only [a, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun g _ => sum_congr rfl fun y _ => by ring
  have hsplit : ∑ x, ∑ g, ∑ y, a x g y * (Real.logb 2 (prevLaw π p g y) - Real.logb 2 (π y) +
      Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mapKernel p g x y)) =
      ∑ x, ∑ g, ∑ y, a x g y * (Real.logb 2 (prevLaw π p g y) - Real.logb 2 (π y)) +
        ∑ x, ∑ g, ∑ y, a x g y * Real.logb 2 (mixKernel ρ p x y) -
        ∑ x, ∑ g, ∑ y, a x g y * Real.logb 2 (mapKernel p g x y) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun g _ => sum_congr rfl fun y _ => by ring
  rw [hsplit, hT1, hT2, hT3] at hle
  linarith

/-- (lifts) with `G' = F₋`: `n σ ≤ ℓ ∑_i (Pr{X_i ≠ F₋_i(Y_i)} - p)`. -/
theorem sum_jointLaw_logb_le_prev (hp0 : 0 < p) (hp1 : p < 1) (hρ : IsLaw ρ)
    (hπ : IsStationary (mixKernel ρ p) π) :
    ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y *
      (Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mixKernel ρ p y x)) ≤
      logOdds p * ∑ i, (mismatchPrev (siteMapLaw ρ i) (siteLaw π i) p - p) := by
  have h1 := sum_jointLaw_logb_le_fwd hp0 hp1 hρ hπ
  have h2 := le_sum_jointLaw_logb_swap hp0 hp1 hρ hπ
  have hfwd : ∑ x, π x * ∑ g, ρ g * ∑ y, mapKernel p g x y * Real.logb 2 (mapKernel p g x y) =
      ∑ i, pairSite (siteMapLaw ρ i) (siteLaw π i) p
        (fun h a c => Real.logb 2 (flipProb p (xor (h a) c))) := by
    calc _ = ∑ i, ∑ x, π x * ∑ g, ρ g * ∑ y, mapKernel p g x y *
            Real.logb 2 (flipProb p (xor (g i (x i)) (y i))) := by
          simp only [logb_mapKernel hp0 hp1, sum_mul_sum_comm]
      _ = _ := sum_congr rfl fun i _ => sum_pairExp_site ρ π p i
          (fun h a c => Real.logb 2 (flipProb p (xor (h a) c)))
  have hbwd : ∑ w, π w * ∑ g, ρ g * ∑ x, mapKernel p g w x *
      ∑ y, mixKernel ρ p x y * Real.logb 2 (mapKernel p g y x) =
      ∑ i, tripleSite (siteMapLaw ρ i) (siteLaw π i) p
        (fun h b c => Real.logb 2 (flipProb p (xor (h c) b))) := by
    calc _ = ∑ i, ∑ w, π w * ∑ g, ρ g * ∑ x, mapKernel p g w x *
            ∑ y, mixKernel ρ p x y * Real.logb 2 (flipProb p (xor (g i (y i)) (x i))) := by
          simp only [logb_mapKernel hp0 hp1, sum_mul_sum_comm]
      _ = _ := sum_congr rfl fun i _ => sum_tripleExp_site ρ π p i
          (fun h b c => Real.logb 2 (flipProb p (xor (h c) b)))
  have hsite : ∀ i, pairSite (siteMapLaw ρ i) (siteLaw π i) p
      (fun h a c => Real.logb 2 (flipProb p (xor (h a) c))) -
      tripleSite (siteMapLaw ρ i) (siteLaw π i) p
        (fun h b c => Real.logb 2 (flipProb p (xor (h c) b))) =
      logOdds p * (mismatchPrev (siteMapLaw ρ i) (siteLaw π i) p - p) := fun i =>
    pairSite_sub_tripleSite (siteStat hρ hπ i) hp0 hp1
  rw [hfwd] at h1
  rw [hbwd] at h2
  have e : ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y *
      (Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mixKernel ρ p y x)) =
      ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y * Real.logb 2 (mixKernel ρ p x y) -
        ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y * Real.logb 2 (mixKernel ρ p y x) := by
    simp only [← sum_sub_distrib, mul_sub]
  rw [e, mul_sum, ← sum_congr rfl fun i _ => hsite i, sum_sub_distrib]
  linarith

/-! ## `σ ≤ Γ min(r̄, 1 - r̄) ≤ Γ / 2` -/

/-- **Theorem 10, last row (edgeless graphs).** For a law `ρ` on fields of maps, flip rate
`0 < p ≤ 1/2` and every stationary law `π`, `σ ≤ Γ min(r̄, 1 - r̄)`, where `r̄` is the average
reset probability. -/
theorem timeAsymmetry_mix_le (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hρ : IsLaw ρ)
    (hπ : IsStationary (mixKernel ρ p) π) :
    timeAsymmetry (mixKernel ρ p) π ≤ asymConst p * min (meanReset ρ) (1 - meanReset ρ) := by
  have hp1 : p < 1 := by linarith
  have hP := mixKernel_pos hρ hp0 hp1
  rw [Positive.timeAsymmetry_eq hπ hP (sum_mixKernel hρ)]
  set T := ∑ x, ∑ y, jointLaw (mixKernel ρ p) π x y *
    (Real.logb 2 (mixKernel ρ p x y) - Real.logb 2 (mixKernel ρ p y x))
  have hℓ := logOdds_nonneg hp0 hp
  have hΓ := asymConst_nonneg hp0 hp
  set r := ∑ i, resetProb ρ i
  have hT1 : T ≤ asymConst p * r := by
    have e1 : ∑ i, excessNext (siteMapLaw ρ i) (siteLaw π i) p ≤
        ∑ i, resetProb ρ i * (1 / 2 - p) := sum_le_sum fun i _ => by
      rw [resetProb_eq]; exact excessNext_le (siteStat hρ hπ i) hp0 hp
    have := mul_le_mul_of_nonneg_left e1 hℓ
    rw [← sum_mul] at this
    calc T ≤ _ := sum_jointLaw_logb_le_next hp0 hp1 hρ hπ
      _ ≤ _ := this
      _ = asymConst p * r := by unfold asymConst; ring
  have hT2 : T ≤ asymConst p * (Fintype.card V - r) := by
    have e2 : ∑ i, (mismatchPrev (siteMapLaw ρ i) (siteLaw π i) p - p) ≤
        ∑ i, (1 - resetProb ρ i) * (1 / 2 - p) := sum_le_sum fun i _ => by
      rw [resetProb_eq]; exact mismatchPrev_le (siteStat hρ hπ i) hp0 hp
    have e3 : ∑ i, (1 - resetProb ρ i) * (1 / 2 - p) = (Fintype.card V - r) * (1 / 2 - p) := by
      rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    calc T ≤ _ := sum_jointLaw_logb_le_prev hp0 hp1 hρ hπ
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 hℓ
      _ = asymConst p * (Fintype.card V - r) := by rw [e3]; unfold asymConst; ring
  unfold meanReset
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero, div_zero, sub_zero, min_eq_left zero_le_one, mul_zero]
  · have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    rw [mul_min_of_nonneg _ _ hΓ]
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hn', mul_div_assoc', div_mul_cancel₀ _ hn'.ne']
      exact hT1
    · rw [div_le_iff₀ hn', one_sub_div hn'.ne', mul_div_assoc', div_mul_cancel₀ _ hn'.ne']
      exact hT2

/-- `σ ≤ Γ / 2` for every law on fields of maps. -/
theorem timeAsymmetry_mix_le_half (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hρ : IsLaw ρ)
    (hπ : IsStationary (mixKernel ρ p) π) :
    timeAsymmetry (mixKernel ρ p) π ≤ asymConst p / 2 := by
  refine (timeAsymmetry_mix_le hp0 hp hρ hπ).trans ?_
  have hm : min (meanReset ρ) (1 - meanReset ρ) ≤ 1 / 2 := by
    rcases le_total (meanReset ρ) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  calc asymConst p * min (meanReset ρ) (1 - meanReset ρ) ≤ asymConst p * (1 / 2) :=
        mul_le_mul_of_nonneg_left hm (asymConst_nonneg hp0 hp)
    _ = asymConst p / 2 := by ring

/-! ## Shared systems on edgeless graphs -/

variable {R : ℕ} {B : SignalBudget} {P : Config V → Config V → ℝ}

/-- **Theorem 10, edgeless graphs, for the shared model.** Every shared system on the edgeless
graph (any range, any budget, no observation constraint) is a mixture of site maps with
`σ ≤ Γ min(r̄, 1 - r̄)`. -/
theorem timeAsymmetry_le_of_isSharedSystem_bot (h : IsSharedSystem (⊥ : SimpleGraph V) R p B P π)
    (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ ρ : (V → Bool → Bool) → ℝ, IsLaw ρ ∧ P = mixKernel ρ p ∧
      timeAsymmetry P π ≤ asymConst p * min (meanReset ρ) (1 - meanReset ρ) := by
  have hπ : IsStationary P π := by obtain ⟨_, _, _, -, -, -, -, hπ⟩ := h; exact hπ
  obtain ⟨-, ρ, hρ, rfl⟩ := isSharedSystem_bot_mix h
  exact ⟨ρ, hρ, rfl, timeAsymmetry_mix_le hp0 hp hρ hπ⟩

/-- `σ ≤ Γ / 2` for every shared system on the edgeless graph. -/
theorem timeAsymmetry_le_half_of_isSharedSystem_bot
    (h : IsSharedSystem (⊥ : SimpleGraph V) R p B P π) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    timeAsymmetry P π ≤ asymConst p / 2 := by
  have hπ : IsStationary P π := by obtain ⟨_, _, _, -, -, -, -, hπ⟩ := h; exact hπ
  obtain ⟨-, ρ, hρ, rfl⟩ := isSharedSystem_bot_mix h
  exact timeAsymmetry_mix_le_half hp0 hp hρ hπ

/-- `A_{R,k}(G) ≤ Γ / 2` on every edgeless graph, for every width and budget. -/
theorem asymSh_bot_le (hp0 : 0 < p) (hp : p ≤ 1 / 2) (B : SignalBudget) (R k : ℕ) :
    asymSh (⊥ : SimpleGraph V) p B R k ≤ asymConst p / 2 :=
  Real.sSup_le
    (fun _ ⟨_, _, h, _, hσ⟩ => hσ ▸ timeAsymmetry_le_half_of_isSharedSystem_bot h hp0 hp)
    (div_nonneg (asymConst_nonneg hp0 hp) zero_le_two)

/-- The same with coin records. -/
theorem asymCoinSh_bot_le (hp0 : 0 < p) (hp : p ≤ 1 / 2) (B : SignalBudget) (R k : ℕ) :
    asymCoinSh (⊥ : SimpleGraph V) p B R k ≤ asymConst p / 2 :=
  Real.sSup_le
    (fun _ ⟨_, _, h, _, hσ⟩ => hσ ▸ timeAsymmetry_le_half_of_isSharedSystem_bot h hp0 hp)
    (div_nonneg (asymConst_nonneg hp0 hp) zero_le_two)

/-! ## A shared system on the edgeless graph that resets half of the time -/

/-- The law of a site map that keeps the bit with probability `1/2` and resets it to a fair
constant otherwise. -/
def halfReset (h : Bool → Bool) : ℝ := if h = id then 1 / 2 else if h = not then 0 else 1 / 4

theorem halfReset_values : halfReset id = 1 / 2 ∧ halfReset not = 0 ∧
    halfReset (fun _ => true) = 1 / 4 ∧ halfReset (fun _ => false) = 1 / 4 := by
  have h1 : (not : Bool → Bool) ≠ id := by decide
  have h2 : (fun _ => true : Bool → Bool) ≠ id := by decide
  have h3 : (fun _ => true : Bool → Bool) ≠ not := by decide
  have h4 : (fun _ => false : Bool → Bool) ≠ id := by decide
  have h5 : (fun _ => false : Bool → Bool) ≠ not := by decide
  simp only [halfReset, h1, h2, h3, h4, h5, ite_true, ite_false]
  norm_num

theorem isLaw_halfReset : IsLaw halfReset where
  nonneg h := by unfold halfReset; split_ifs <;> norm_num
  sum_eq_one := by
    obtain ⟨h1, h2, h3, h4⟩ := halfReset_values
    rw [sum_boolMap, h1, h2, h3, h4]
    norm_num

/-- The system of independent half resets is a shared system on the edgeless graph (with a
constant signal, so under every budget allowing the one-point law), with uniform stationary
law. -/
theorem isSharedSystem_halfReset (R : ℕ) (hB : B 1 pointLaw) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSharedSystem (⊥ : SimpleGraph V) R p B (mixKernel (prodMapLaw fun _ => halfReset) p)
      uniformLaw := by
  refine isSharedSystem_of_isFlipSystem ⟨siteMapDyn ⊥ R (fun _ => halfReset)
    (fun _ => isLaw_halfReset), hp0, hp1, flipDyn_siteMapDyn_kernel _ hp0 hp1,
    isStationary_coin.isLaw, fun y => ?_⟩ hB
  have hcol : ∀ b : Bool, siteKernel halfReset p true b + siteKernel halfReset p false b = 1 := by
    obtain ⟨h1, h2, h3, h4⟩ := halfReset_values
    intro b
    simp only [siteKernel, sum_boolMap, h1, h2, h3, h4, id, flipProb]
    cases b <;> simp <;> ring
  have hsum : ∑ x, mixKernel (prodMapLaw fun _ => halfReset) p x y = 1 := by
    simp only [mixKernel_prodMapLaw]
    rw [sum_prod_sites (fun v b => siteKernel halfReset p b (y v))]
    exact prod_eq_one fun v _ => hcol (y v)
  unfold uniformLaw
  rw [← mul_sum, hsum, mul_one]

/-- In this system every site resets with probability `1/2`: `r̄ = 1/2`. -/
theorem meanReset_halfReset [Nonempty V] :
    meanReset (prodMapLaw fun _ : V => halfReset) = 1 / 2 := by
  obtain ⟨-, -, h3, h4⟩ := halfReset_values
  have hr : ∀ i : V, resetProb (prodMapLaw fun _ : V => halfReset) i = 1 / 2 := by
    intro i
    rw [resetProb_eq, siteMapLaw_prodMapLaw (fun _ => isLaw_halfReset), resetMass, h3, h4]
    norm_num
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold meanReset
  simp only [hr, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Irrev.Share.Edge
