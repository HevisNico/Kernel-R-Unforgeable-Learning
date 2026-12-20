import IrrevReplConcMcDiarmid
import IrrevMatrixNoise
import IrrevCapRenyi

/-!
# A common distance estimate, eq. (mindist)

"When does shared randomness change what a graph can hide?", section "Masks for the two
large-budget constructions":

> Set `q = 𝓛(AU ⊕ E)` for uniform `U` on `d` bits and independent flips. For any residual `Z`,
> `log q(Z) ≤ n log(1-p) - ℓ min_v |Z ⊕ Av|`. When `Z` has independent coordinates, possibly with
> different biases,
> `E min_v |Z ⊕ Av| ≥ min_v E|Z ⊕ Av| - √(n d ln 2 / 2)`. (mindist)
> For each `v`, the exponential moment of the mean minus the distance at parameter `s > 0` is at
> most `exp(n s² / 8)`. Bound the maximum exponential by the sum over `2^d` choices and minimize
> `d ln 2 / s + n s / 8`.

Expectations under independent coordinates are the finite sums `Irrev.Repl.Conc.expect μ` of the
product law `prodLaw μ`; the exponential moment is `Irrev.Repl.Conc.expect_exp_le` (Hoeffding's
lemma, one coordinate at a time). The estimate is proved for any finite family of functions with
bounded differences, then specialized to Hamming distances.

## Main results
* `le_two_sqrt_mul`: `X ≤ a/s + b s` for all `s > 0` gives `X ≤ 2 √(a b)`.
* `expect_inf_ge`: for a family `g_j` (`j ∈ J`) with bounded differences `c`,
  `min_j E g_j - √((∑ c_i²) ln |J| / 2) ≤ E min_j g_j`.
* `expect_minDist_ge` (**eq. (mindist)**): for independent coordinates and words `w_j`,
  `min_j E|Z ⊕ w_j| - √(n ln |J| / 2) ≤ E min_j |Z ⊕ w_j|`; with `|J| = 2^d` words,
  `ln |J| = d ln 2`.
* `expect_hammingDist_bitLaw`: under independent flips of rate `θ`, `E|Z ⊕ w| = n θ + (1-2θ)|w|`.
* `logb_noiseLaw_le`: `log q(z) ≤ n log(1-p) - ℓ min_v |z ⊕ Av|` for `0 < p ≤ 1/2`.
-/

noncomputable section

open Finset Real
open scoped Matrix

namespace Irrev.Share.Mask

open Irrev Irrev.Repl.Conc

/-! ## Minimizing `a / s + b s` -/

/-- If `X ≤ a / s + b s` for every `s > 0` (`a, b ≥ 0`), then `X ≤ 2 √(a b)`. -/
theorem le_two_sqrt_mul {X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ s : ℝ, 0 < s → X ≤ a / s + b * s) : X ≤ 2 * √(a * b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_mul, sqrt_zero, mul_zero]
    by_contra hX
    push Not at hX
    have hs : 0 < X / (b + 1) := div_pos hX (by linarith)
    have h1 := h _ hs
    rw [zero_div, zero_add] at h1
    have : b * (X / (b + 1)) < X := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  rcases hb.eq_or_lt with rfl | hb'
  · rw [mul_zero, sqrt_zero, mul_zero]
    by_contra hX
    push Not at hX
    have hs : 0 < (a + 1) / X := div_pos (by linarith) hX
    have h1 := h _ hs
    rw [zero_mul, add_zero, div_div_eq_mul_div, div_eq_mul_inv] at h1
    have : a * X * (a + 1)⁻¹ < X := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hsa := sqrt_pos.2 ha'
  have hsb := sqrt_pos.2 hb'
  have h1 := h (√a / √b) (div_pos hsa hsb)
  have e : a / (√a / √b) + b * (√a / √b) = 2 * √(a * b) := by
    rw [sqrt_mul ha]
    field_simp
    rw [sq_sqrt ha, sq_sqrt hb]
    ring
  linarith

/-! ## The estimate for functions with bounded differences -/

section Bounded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  {μ : ∀ i, Ω i → ℝ}

theorem expect_sub_const (hμ : ∀ i, IsLaw (μ i)) (r : ℝ) (F : (∀ i, Ω i) → ℝ) :
    expect μ (fun ω => r - F ω) = r - expect μ F := by
  unfold Irrev.Repl.Conc.expect
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_prodLaw hμ, one_mul]

theorem expect_sum {J : Type*} [Fintype J] (F : J → (∀ i, Ω i) → ℝ) :
    expect μ (fun ω => ∑ j, F j ω) = ∑ j, expect μ (F j) := by
  unfold Irrev.Repl.Conc.expect
  simp only [mul_sum]
  exact sum_comm

/-- Jensen for the exponential: `exp (s E M) ≤ E exp (s M)`. -/
theorem exp_mul_expect_le (hμ : ∀ i, IsLaw (μ i)) (s : ℝ) (M : (∀ i, Ω i) → ℝ) :
    exp (s * expect μ M) ≤ expect μ (fun ω => exp (s * M ω)) := by
  have h := convexOn_exp.map_sum_le (t := univ) (w := prodLaw μ) (p := fun ω => s * M ω)
    (fun ω _ => prodLaw_nonneg hμ ω) (sum_prodLaw hμ) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  unfold Irrev.Repl.Conc.expect
  convert h using 2
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => by ring

/-- **The common distance estimate, abstract form.** For a finite nonempty family `g_j` of
functions of independent coordinates, each with bounded differences `c`,
`min_j E g_j - √((∑ c_i²) ln |J| / 2) ≤ E min_j g_j`. -/
theorem expect_inf_ge {J : Type*} [Fintype J] [Nonempty J] (hμ : ∀ i, IsLaw (μ i)) {c : ι → ℝ}
    (g : J → (∀ i, Ω i) → ℝ) (hg : ∀ j, BoundedDiff c (g j)) :
    univ.inf' univ_nonempty (fun j => expect μ (g j)) -
        √((∑ i, c i ^ 2) * Real.log (Fintype.card J) / 2) ≤
      expect μ (fun ω => univ.inf' univ_nonempty (fun j => g j ω)) := by
  set E : J → ℝ := fun j => expect μ (g j) with hE
  set C := ∑ i, c i ^ 2 with hC
  let M : (∀ i, Ω i) → ℝ := fun ω => univ.sup' univ_nonempty (fun j => E j - g j ω)
  have hpt : ∀ ω, univ.inf' univ_nonempty E - M ω ≤ univ.inf' univ_nonempty (fun j => g j ω) := by
    intro ω
    refine le_inf' _ _ fun j _ => ?_
    have h1 : univ.inf' univ_nonempty E ≤ E j := inf'_le _ (mem_univ j)
    have h2 : E j - g j ω ≤ M ω := le_sup' (fun j => E j - g j ω) (mem_univ j)
    linarith
  have hJ : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hlog : 0 ≤ Real.log (Fintype.card J) := Real.log_nonneg hJ
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => sq_nonneg _
  have hM : expect μ M ≤ 2 * √(Real.log (Fintype.card J) * (C / 8)) := by
    refine le_two_sqrt_mul hlog (by positivity) fun s hs => ?_
    have hexp : ∀ ω, exp (s * M ω) ≤ ∑ j, exp (s * (E j - g j ω)) := by
      intro ω
      obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' univ_nonempty (fun j => E j - g j ω)
      change exp (s * univ.sup' univ_nonempty (fun j => E j - g j ω)) ≤ _
      rw [hj]
      exact single_le_sum (f := fun j => exp (s * (E j - g j ω))) (fun _ _ => (exp_pos _).le)
        (mem_univ j)
    have hmom : ∀ j, expect μ (fun ω => exp (s * (E j - g j ω))) ≤ exp (s ^ 2 * C / 8) := by
      intro j
      have hng : BoundedDiff c (fun ω => -g j ω) := fun i ω ω' h => by
        rw [show -g j ω - -g j ω' = -(g j ω - g j ω') by ring, abs_neg]
        exact hg j i ω ω' h
      have := expect_exp_le hμ hng s
      rw [expect_neg] at this
      have hfun : (fun ω => exp (s * (E j - g j ω))) =
          fun ω => exp (s * (-g j ω - -expect μ (g j))) := by
        funext ω
        simp only [hE]
        ring_nf
      rw [hfun]
      exact this
    have hchain : exp (s * expect μ M) ≤ Fintype.card J * exp (s ^ 2 * C / 8) := by
      calc exp (s * expect μ M) ≤ expect μ (fun ω => exp (s * M ω)) := exp_mul_expect_le hμ s M
        _ ≤ expect μ (fun ω => ∑ j, exp (s * (E j - g j ω))) := expect_mono hμ hexp
        _ = ∑ j, expect μ (fun ω => exp (s * (E j - g j ω))) := expect_sum _
        _ ≤ ∑ _j : J, exp (s ^ 2 * C / 8) := sum_le_sum fun j _ => hmom j
        _ = Fintype.card J * exp (s ^ 2 * C / 8) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
    have hlogle := Real.log_le_log (exp_pos _) hchain
    rw [Real.log_exp, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp] at hlogle
    rw [div_add' _ _ _ hs.ne', le_div_iff₀ hs]
    nlinarith
  have hsq : 2 * √(Real.log (Fintype.card J) * (C / 8)) = √(C * Real.log (Fintype.card J) / 2) := by
    rw [show C * Real.log (Fintype.card J) / 2 = 2 ^ 2 * (Real.log (Fintype.card J) * (C / 8)) by
      ring, sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num), sqrt_sq (by norm_num)]
  calc univ.inf' univ_nonempty E - √(C * Real.log (Fintype.card J) / 2)
      ≤ univ.inf' univ_nonempty E - expect μ M := by rw [← hsq]; linarith
    _ = expect μ (fun ω => univ.inf' univ_nonempty E - M ω) := (expect_sub_const hμ _ _).symm
    _ ≤ expect μ (fun ω => univ.inf' univ_nonempty (fun j => g j ω)) := expect_mono hμ hpt

end Bounded

/-! ## Hamming distances -/

section Hamming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamming distance to a fixed word changes by at most one with one coordinate. -/
theorem boundedDiff_hammingDist (w : ι → ZMod 2) :
    BoundedDiff (fun _ => (1 : ℝ)) (Ω := fun _ => ZMod 2) (fun z => (hammingDist z w : ℝ)) := by
  intro i ω ω' h
  have h1 : hammingDist ω ω' ≤ 1 := by
    unfold hammingDist
    refine (card_le_card (t := {i}) fun j hj => ?_).trans (card_singleton i).le
    simp only [mem_filter, mem_univ, true_and] at hj
    rw [mem_singleton]
    by_contra hji
    exact hj (h j hji)
  have t1 := hammingDist_triangle ω ω' w
  have t2 := hammingDist_triangle ω' ω w
  rw [hammingDist_comm ω' ω] at t2
  have c1 : (hammingDist ω w : ℝ) ≤ hammingDist ω ω' + hammingDist ω' w := by exact_mod_cast t1
  have c2 : (hammingDist ω' w : ℝ) ≤ hammingDist ω ω' + hammingDist ω w := by exact_mod_cast t2
  have c3 : (hammingDist ω ω' : ℝ) ≤ 1 := by exact_mod_cast h1
  rw [abs_le]
  constructor <;> linarith

/-- **Eq. (mindist).** For independent coordinates (laws `μ i` on `𝔽₂`) and a finite nonempty
family of words `w_j`, `min_j E|Z ⊕ w_j| - √(n ln |J| / 2) ≤ E min_j |Z ⊕ w_j|`. -/
theorem expect_minDist_ge {J : Type*} [Fintype J] [Nonempty J] {μ : ι → ZMod 2 → ℝ}
    (hμ : ∀ i, IsLaw (μ i)) (w : J → ι → ZMod 2) :
    univ.inf' univ_nonempty (fun j => expect μ (fun z => (hammingDist z (w j) : ℝ))) -
        √(Fintype.card ι * Real.log (Fintype.card J) / 2) ≤
      expect μ (fun z => univ.inf' univ_nonempty (fun j => (hammingDist z (w j) : ℝ))) := by
  have h := expect_inf_ge (Ω := fun _ => ZMod 2) hμ (c := fun _ => 1)
    (fun j z => (hammingDist z (w j) : ℝ)) fun j => boundedDiff_hammingDist (w j)
  simpa using h

/-- The expectation of a function of one coordinate. -/
theorem expect_coord {μ : ι → ZMod 2 → ℝ} (hμ : ∀ i, IsLaw (μ i)) (i : ι) (f : ZMod 2 → ℝ) :
    expect μ (fun z => f (z i)) = ∑ b, μ i b * f b := by
  have h := expect_avg (Ω := fun _ => ZMod 2) hμ i (fun z => f (z i))
  simp only [Function.update_self] at h
  rw [← h, expect_const hμ]

omit [DecidableEq ι] in
/-- The Hamming distance as a sum of mismatch indicators. -/
theorem hammingDist_eq_sum (z w : ι → ZMod 2) :
    (hammingDist z w : ℝ) = ∑ i, if z i ≠ w i then 1 else 0 := by
  unfold hammingDist
  rw [card_filter]
  push_cast
  rfl

/-- `E|Z ⊕ w| = ∑_i Pr[Z_i ≠ w_i]` under independent coordinates. -/
theorem expect_hammingDist {μ : ι → ZMod 2 → ℝ} (hμ : ∀ i, IsLaw (μ i)) (w : ι → ZMod 2) :
    expect μ (fun z => (hammingDist z w : ℝ)) =
      ∑ i, ∑ b, μ i b * (if b ≠ w i then 1 else 0) := by
  simp only [hammingDist_eq_sum]
  rw [expect_sum (Ω := fun _ => ZMod 2) (fun i z => if z i ≠ w i then (1 : ℝ) else 0)]
  exact sum_congr rfl fun i _ => expect_coord hμ i (fun b => if b ≠ w i then 1 else 0)

/-- Under independent flips of rate `θ`, `E|Z ⊕ w| = n θ + (1 - 2θ) |w|`. -/
theorem expect_hammingDist_bitLaw (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (w : ι → ZMod 2) :
    expect (fun _ : ι => Irrev.Cap.bitLaw θ) (fun z => (hammingDist z w : ℝ)) =
      Fintype.card ι * θ + (1 - 2 * θ) * hammingNorm w := by
  rw [expect_hammingDist (fun _ => Irrev.Cap.bitLaw_isLaw h0 h1)]
  have hn : (hammingNorm w : ℝ) = ∑ i, if w i ≠ 0 then 1 else 0 := by
    unfold hammingNorm
    rw [card_filter]
    push_cast
    rfl
  rw [hn, mul_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (w i) with h | h
  · simp [h, Irrev.Cap.bitLaw]
  · simp [h, Irrev.Cap.bitLaw]
    ring

omit [DecidableEq ι] in
/-- Independent flips of rate `θ` as a product law. -/
theorem bernProd_eq_prodLaw (θ : ℝ) :
    Irrev.Matrix.bernProd (ι := ι) θ = prodLaw (Ω := fun _ => ZMod 2)
      (fun _ => Irrev.Cap.bitLaw θ) := rfl

end Hamming

/-! ## The likelihood of a residual -/

section Likelihood

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]

/-- `min_v |z ⊕ Av|`, the distance from `z` to the image of `A`. -/
def minDist (A : Matrix ι β (ZMod 2)) (z : ι → ZMod 2) : ℝ :=
  univ.inf' univ_nonempty fun v : β → ZMod 2 => (hammingDist z (A *ᵥ v) : ℝ)

theorem minDist_le (A : Matrix ι β (ZMod 2)) (z : ι → ZMod 2) (v : β → ZMod 2) :
    minDist A z ≤ hammingDist z (A *ᵥ v) :=
  inf'_le _ (mem_univ v)

theorem minDist_nonneg (A : Matrix ι β (ZMod 2)) (z : ι → ZMod 2) : 0 ≤ minDist A z :=
  le_inf' _ _ fun _ _ => Nat.cast_nonneg _

theorem hammingNorm_sub (z w : ι → ZMod 2) : hammingNorm (z - w) = hammingDist z w := by
  unfold hammingNorm hammingDist
  congr 1
  ext i
  simp [sub_eq_zero]

/-- `Pr[E = e] = (1-p)^n (p/(1-p))^{|e|}` for independent flips of rate `p < 1`. -/
theorem bernProd_eq_pow {p : ℝ} (hp1 : p < 1) (e : ι → ZMod 2) :
    Irrev.Matrix.bernProd p e = (1 - p) ^ Fintype.card ι * (p / (1 - p)) ^ hammingNorm e := by
  unfold Irrev.Matrix.bernProd hammingNorm
  have h1p : 1 - p ≠ 0 := by linarith
  have hpt : ∀ i, (if e i = 1 then p else 1 - p) =
      (1 - p) * (if e i ≠ 0 then p / (1 - p) else 1) := by
    intro i
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (e i) with h | h
    · simp [h]
    · simp [h]
      field_simp
  rw [prod_congr rfl fun i _ => hpt i, prod_mul_distrib, prod_const, card_univ, prod_ite,
    prod_const, prod_const_one, mul_one]

/-- **The likelihood bound.** For `0 < p ≤ 1/2`, `log₂ q(z) ≤ n log₂(1-p) - ℓ min_v |z ⊕ Av|`,
where `q = 𝓛(AU ⊕ E)` and `ℓ = log₂((1-p)/p)`. -/
theorem logb_noiseLaw_le (A : Matrix ι β (ZMod 2)) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (z : ι → ZMod 2) :
    Real.logb 2 (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) z) ≤
      Fintype.card ι * Real.logb 2 (1 - p) - Real.logb 2 ((1 - p) / p) * minDist A z := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  set r := p / (1 - p) with hr
  have hr0 : 0 < r := div_pos hp0 h1p
  have hr1 : r ≤ 1 := by rw [hr, div_le_one h1p]; linarith
  obtain ⟨v₀, -, hv₀⟩ := exists_mem_eq_inf' univ_nonempty
    fun v : β → ZMod 2 => (hammingDist z (A *ᵥ v) : ℝ)
  set K := hammingDist z (A *ᵥ v₀) with hK
  have hmin : minDist A z = K := hv₀
  have hle : ∀ u : β → ZMod 2, Irrev.Matrix.bernProd p (z - A *ᵥ u) ≤
      (1 - p) ^ Fintype.card ι * r ^ K := by
    intro u
    rw [bernProd_eq_pow hp1, hammingNorm_sub, ← hr]
    have hKu : K ≤ hammingDist z (A *ᵥ u) := by
      have := minDist_le A z u
      rw [hmin] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 hKu) (by positivity)
  have hpos : 0 < Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) z := by
    unfold Irrev.Matrix.noiseLaw
    refine sum_pos' (fun u _ => mul_nonneg (by positivity) ?_) ⟨0, mem_univ _, ?_⟩
    · rw [bernProd_eq_pow hp1]; positivity
    · rw [bernProd_eq_pow hp1]; positivity
  have hq : Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) z ≤
      (1 - p) ^ Fintype.card ι * r ^ K := by
    unfold Irrev.Matrix.noiseLaw
    calc ∑ u : β → ZMod 2, ((2 : ℝ) ^ Fintype.card β)⁻¹ *
          Irrev.Matrix.bernProd p (z - A *ᵥ u)
        ≤ ∑ _u : β → ZMod 2, ((2 : ℝ) ^ Fintype.card β)⁻¹ *
          ((1 - p) ^ Fintype.card ι * r ^ K) :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hle u) (by positivity)
      _ = (1 - p) ^ Fintype.card ι * r ^ K := by
          rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
          push_cast
          field_simp
  have hlog := Real.logb_le_logb_of_le one_lt_two hpos hq
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at hlog
  have hℓ : Real.logb 2 ((1 - p) / p) = -Real.logb 2 r := by
    rw [hr, ← Real.logb_inv, inv_div]
  rw [hℓ, hmin]
  linarith

end Likelihood

end Irrev.Share.Mask
