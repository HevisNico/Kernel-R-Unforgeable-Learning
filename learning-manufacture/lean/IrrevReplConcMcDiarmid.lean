import IrrevModel
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Bounded differences on finite product spaces

The concentration tool [8] used by Lemma 2 of the replacement note ("What does the graph decide?
A replacement theorem for hidden communication on graphs", pages 5-6): McDiarmid's inequality for
a finite product of finite laws, in elementary finite sums.

* `hoeffding_finite`: Hoeffding's lemma for a finite law. If `x` takes values whose pairwise
  differences are at most `c`, then `∑_a q(a) e^{t (x(a) - E x)} ≤ e^{t² c² / 8}`. It comes from
  Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` applied to the measure of the
  probability mass function `q`.
* `prodLaw μ ω = ∏_i μ_i(ω_i)` is the product law on `∀ i, Ω i`, `expect μ g` the expectation
  and `BoundedDiff c g` says that changing the coordinate `i` alone changes `g` by at most `c i`.
* `sum_prodLaw_avg`: averaging out one coordinate does not change an expectation (a finite
  Fubini identity, proved with the involution `(ω, a) ↦ (ω[k ↦ a], ω_k)`).
* `expect_exp_le`: `E e^{t (g - E g)} ≤ e^{t² ∑ c_i² / 8}` (Doob martingale in finite sums:
  integrate out one coordinate at a time and apply Hoeffding's lemma to each step).
* `mcdiarmid_upper`, `mcdiarmid_lower`, `mcdiarmid`: for `t ≥ 0`,
  `Pr[g - E g ≥ t] ≤ e^{-2t² / ∑ c_i²}`, the same for the lower tail, and
  `Pr[|g - E g| ≥ t] ≤ 2 e^{-2t² / ∑ c_i²}`.
* `abs_sub_expect_le`: values within `M` of each other stay within `M` of the mean.
* `expect_abs_sub_le`: if moreover `|g - E g| ≤ M`, then
  `E |g - E g| ≤ t + M · 2 e^{-2t² / ∑ c_i²}` for every `t ≥ 0`.
-/

noncomputable section

namespace Irrev.Repl.Conc

open Finset Real Irrev

/-! ## Hoeffding's lemma for a finite law -/

open MeasureTheory ProbabilityTheory in
/-- **Hoeffding's lemma** for a finite law `q`: if the values of `x` differ pairwise by at most
`c`, then `∑_a q(a) e^{t (x(a) - ∑_b q(b) x(b))} ≤ e^{t² c² / 8}`. -/
theorem hoeffding_finite {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsLaw q) {x : α → ℝ}
    {c : ℝ} (hx : ∀ a b, |x a - x b| ≤ c) (t : ℝ) :
    ∑ a, q a * exp (t * (x a - ∑ b, q b * x b)) ≤ exp (t ^ 2 * c ^ 2 / 8) := by
  have hne : (univ : Finset α).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hq.sum_eq_one
    rw [h, sum_empty] at this
    exact zero_ne_one this
  obtain ⟨a₀, -, ha₀⟩ := exists_min_image univ x hne
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let p : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (q a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hq.nonneg a), hq.sum_eq_one,
      ENNReal.ofReal_one])
  have hint : ∀ g : α → ℝ, ∫ a, g a ∂p.toMeasure = ∑ a, q a * g a := by
    intro g
    rw [PMF.integral_eq_sum]
    refine sum_congr rfl fun a _ => ?_
    simp [p, ENNReal.toReal_ofReal (hq.nonneg a)]
  have hm : AEMeasurable x p.toMeasure :=
    (measurable_of_countable x).aemeasurable
  have hb : ∀ᵐ a ∂p.toMeasure, x a ∈ Set.Icc (x a₀) (x a₀ + c) := by
    refine ae_of_all _ fun a => ⟨ha₀ a (mem_univ a), ?_⟩
    have := hx a a₀
    have := le_abs_self (x a - x a₀)
    linarith
  have h := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le t
  rw [mgf, hint, hint x] at h
  have e : (((‖x a₀ + c - x a₀‖₊ / 2) ^ 2 : NNReal) : ℝ) * t ^ 2 / 2 = t ^ 2 * c ^ 2 / 8 := by
    rw [add_sub_cancel_left]
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_ofNat,
      div_pow, sq_abs]
    ring
  rw [e] at h
  exact h

/-! ## Product laws -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- The product law `∏_i μ_i(ω_i)` on `∀ i, Ω i`. -/
def prodLaw (μ : ∀ i, Ω i → ℝ) (ω : ∀ i, Ω i) : ℝ := ∏ i, μ i (ω i)

/-- The expectation of `g` under the product law. -/
def expect (μ : ∀ i, Ω i → ℝ) (g : (∀ i, Ω i) → ℝ) : ℝ := ∑ ω, prodLaw μ ω * g ω

/-- Bounded differences: changing the coordinate `i` alone changes `g` by at most `c i`. -/
def BoundedDiff (c : ι → ℝ) (g : (∀ i, Ω i) → ℝ) : Prop :=
  ∀ i (ω ω' : ∀ i, Ω i), (∀ j, j ≠ i → ω j = ω' j) → |g ω - g ω'| ≤ c i

variable {μ : ∀ i, Ω i → ℝ}

omit [DecidableEq ι] in
theorem prodLaw_nonneg (hμ : ∀ i, IsLaw (μ i)) (ω : ∀ i, Ω i) : 0 ≤ prodLaw μ ω :=
  prod_nonneg fun i _ => (hμ i).nonneg _

theorem sum_prodLaw (hμ : ∀ i, IsLaw (μ i)) : ∑ ω, prodLaw μ ω = 1 := by
  unfold prodLaw
  rw [← Fintype.prod_sum (fun i a => μ i a)]
  exact prod_eq_one fun i _ => (hμ i).sum_eq_one

/-- The product law is a law. -/
theorem isLaw_prodLaw (hμ : ∀ i, IsLaw (μ i)) : IsLaw (prodLaw μ) :=
  ⟨prodLaw_nonneg hμ, sum_prodLaw hμ⟩

theorem expect_const (hμ : ∀ i, IsLaw (μ i)) (r : ℝ) : expect μ (fun _ => r) = r := by
  unfold expect
  rw [← sum_mul, sum_prodLaw hμ, one_mul]

theorem expect_neg (g : (∀ i, Ω i) → ℝ) : expect μ (fun ω => -g ω) = -expect μ g := by
  unfold expect
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun ω _ => by ring

omit [∀ i, Fintype (Ω i)] in
/-- The weights of `ω` and of `ω[k ↦ a]` (an exchange identity used to average out `k`). -/
theorem prodLaw_update_mul (k : ι) (ω : ∀ i, Ω i) (a : Ω k) :
    prodLaw μ (Function.update ω k a) * μ k (ω k) = prodLaw μ ω * μ k a := by
  unfold prodLaw
  rw [← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ (fun i => μ i (ω i))
    (mem_univ k)]
  have hrest : ∏ i ∈ univ.erase k, μ i (Function.update ω k a i) =
      ∏ i ∈ univ.erase k, μ i (ω i) :=
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  ring

/-- Averaging out one coordinate does not change an expectation (finite Fubini). -/
theorem sum_prodLaw_avg (hμ : ∀ i, IsLaw (μ i)) (k : ι) (F : (∀ i, Ω i) → ℝ) :
    ∑ ω, prodLaw μ ω * ∑ a, μ k a * F (Function.update ω k a) = ∑ ω, prodLaw μ ω * F ω := by
  let e : (∀ i, Ω i) × Ω k → (∀ i, Ω i) × Ω k := fun q => (Function.update q.1 k q.2, q.1 k)
  have he : Function.Involutive e := by
    rintro ⟨ω, a⟩
    simp only [e, Function.update_idem, Function.update_eq_self, Function.update_self]
  let G : (∀ i, Ω i) × Ω k → ℝ := fun q => prodLaw μ q.1 * μ k q.2 * F q.1
  have hL : ∑ ω, prodLaw μ ω * ∑ a, μ k a * F (Function.update ω k a) = ∑ q, G (e q) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [G, e]
    rw [prodLaw_update_mul]
    ring
  rw [hL, Fintype.sum_equiv he.toPerm (fun q => G (e q)) G (fun q => rfl)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  simp only [G]
  rw [← sum_mul, ← mul_sum, (hμ k).sum_eq_one]
  ring

theorem expect_mono (hμ : ∀ i, IsLaw (μ i)) {F F' : (∀ i, Ω i) → ℝ} (h : ∀ ω, F ω ≤ F' ω) :
    expect μ F ≤ expect μ F' :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (prodLaw_nonneg hμ ω)

theorem expect_mul_left (r : ℝ) (F : (∀ i, Ω i) → ℝ) :
    expect μ (fun ω => r * F ω) = r * expect μ F := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => by ring

theorem expect_avg (hμ : ∀ i, IsLaw (μ i)) (k : ι) (g : (∀ i, Ω i) → ℝ) :
    expect μ (fun ω => ∑ a, μ k a * g (Function.update ω k a)) = expect μ g :=
  sum_prodLaw_avg hμ k g

/-! ## The exponential moment -/

/-- One martingale step at a time: induction over the set `s` of coordinates on which `g`
depends. -/
theorem expect_exp_le_aux (hμ : ∀ i, IsLaw (μ i)) (c : ι → ℝ) (t : ℝ) (s : Finset ι) :
    ∀ g : (∀ i, Ω i) → ℝ, BoundedDiff c g →
      (∀ ω ω' : ∀ i, Ω i, (∀ i ∈ s, ω i = ω' i) → g ω = g ω') →
      expect μ (fun ω => exp (t * (g ω - expect μ g))) ≤ exp (t ^ 2 * (∑ i ∈ s, c i ^ 2) / 8) := by
  induction s using Finset.induction_on with
  | empty =>
    intro g _ hdep
    have hconst : ∀ ω, expect μ g = g ω := by
      intro ω
      have : g = fun _ => g ω := funext fun ω' => hdep ω' ω (by simp)
      rw [this, expect_const hμ]
    unfold expect
    simp only [sum_empty, mul_zero, zero_div, exp_zero]
    calc ∑ ω, prodLaw μ ω * exp (t * (g ω - ∑ ω', prodLaw μ ω' * g ω'))
        = ∑ ω, prodLaw μ ω := sum_congr rfl fun ω _ => by
          have := hconst ω
          unfold expect at this
          rw [this, sub_self, mul_zero, exp_zero, mul_one]
      _ = 1 := sum_prodLaw hμ
      _ ≤ 1 := le_rfl
  | insert k s hk ih =>
    intro g hg hdep
    let h : (∀ i, Ω i) → ℝ := fun ω => ∑ a, μ k a * g (Function.update ω k a)
    have hEh : expect μ h = expect μ g := expect_avg hμ k g
    have hhdep : ∀ ω ω' : ∀ i, Ω i, (∀ i ∈ s, ω i = ω' i) → h ω = h ω' := by
      intro ω ω' hω
      refine sum_congr rfl fun a _ => ?_
      congr 1
      refine hdep _ _ fun i hi => ?_
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne hik, Function.update_of_ne hik]
        exact hω i ((mem_insert.1 hi).resolve_left hik)
    have hhb : BoundedDiff c h := by
      intro i ω ω' hω
      have hsub : h ω - h ω' = ∑ a, μ k a * (g (Function.update ω k a) -
          g (Function.update ω' k a)) := by
        simp only [h, ← sum_sub_distrib, mul_sub]
      rw [hsub]
      calc |∑ a, μ k a * (g (Function.update ω k a) - g (Function.update ω' k a))|
          ≤ ∑ a, |μ k a * (g (Function.update ω k a) - g (Function.update ω' k a))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, μ k a * c i := sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg ((hμ k).nonneg a)]
            refine mul_le_mul_of_nonneg_left (hg i _ _ fun j hj => ?_) ((hμ k).nonneg a)
            by_cases hjk : j = k
            · subst hjk; simp
            · rw [Function.update_of_ne hjk, Function.update_of_ne hjk]
              exact hω j hj
        _ = c i := by rw [← sum_mul, (hμ k).sum_eq_one, one_mul]
    have hstep : ∀ ω, ∑ a, μ k a * exp (t * (g (Function.update ω k a) - h ω)) ≤
        exp (t ^ 2 * c k ^ 2 / 8) := by
      intro ω
      refine hoeffding_finite (hμ k) (x := fun a => g (Function.update ω k a)) (fun a b => ?_) t
      refine hg k _ _ fun j hj => ?_
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hih := ih h hhb hhdep
    calc expect μ (fun ω => exp (t * (g ω - expect μ g)))
        = expect μ (fun ω => ∑ a, μ k a * exp (t * (g (Function.update ω k a) - expect μ g))) :=
          (expect_avg hμ k _).symm
      _ = expect μ (fun ω => exp (t * (h ω - expect μ h)) *
            ∑ a, μ k a * exp (t * (g (Function.update ω k a) - h ω))) := by
          rw [hEh]
          unfold expect
          refine sum_congr rfl fun ω _ => ?_
          congr 1
          dsimp only
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_left_comm, ← exp_add]
          congr 2
          ring
      _ ≤ expect μ (fun ω => exp (t ^ 2 * c k ^ 2 / 8) * exp (t * (h ω - expect μ h))) :=
          expect_mono hμ fun ω => by
            rw [mul_comm (exp (t ^ 2 * c k ^ 2 / 8))]
            exact mul_le_mul_of_nonneg_left (hstep ω) (exp_pos _).le
      _ = exp (t ^ 2 * c k ^ 2 / 8) * expect μ (fun ω => exp (t * (h ω - expect μ h))) :=
          expect_mul_left _ _
      _ ≤ exp (t ^ 2 * c k ^ 2 / 8) * exp (t ^ 2 * (∑ i ∈ s, c i ^ 2) / 8) :=
          mul_le_mul_of_nonneg_left hih (exp_pos _).le
      _ = exp (t ^ 2 * (∑ i ∈ insert k s, c i ^ 2) / 8) := by
          rw [← exp_add, sum_insert hk]
          congr 1
          ring

/-- The exponential moment bound of bounded differences:
`E e^{t (g - E g)} ≤ e^{t² ∑ c_i² / 8}`. -/
theorem expect_exp_le (hμ : ∀ i, IsLaw (μ i)) {c : ι → ℝ} {g : (∀ i, Ω i) → ℝ}
    (hg : BoundedDiff c g) (t : ℝ) :
    expect μ (fun ω => exp (t * (g ω - expect μ g))) ≤ exp (t ^ 2 * (∑ i, c i ^ 2) / 8) :=
  expect_exp_le_aux hμ c t univ g hg fun ω ω' h => by
    rw [show ω = ω' from funext fun i => h i (mem_univ i)]

/-! ## Tails -/

/-- **McDiarmid's inequality**, upper tail: `Pr[g - E g ≥ t] ≤ e^{-2t² / ∑ c_i²}`. -/
theorem mcdiarmid_upper (hμ : ∀ i, IsLaw (μ i)) {c : ι → ℝ} {g : (∀ i, Ω i) → ℝ}
    (hg : BoundedDiff c g) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ω, (if t ≤ g ω - expect μ g then prodLaw μ ω else 0) ≤
      exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  set C := ∑ i, c i ^ 2 with hC
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => sq_nonneg _
  have hle1 : ∑ ω, (if t ≤ g ω - expect μ g then prodLaw μ ω else 0) ≤ 1 := by
    rw [← sum_prodLaw hμ]
    exact sum_le_sum fun ω _ => by split_ifs <;> simp [prodLaw_nonneg hμ ω]
  rcases hC0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, exp_zero]
    exact hle1
  set s := 4 * t / C with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
  have hpt : ∀ ω, (if t ≤ g ω - expect μ g then prodLaw μ ω else 0) ≤
      exp (-(s * t)) * (prodLaw μ ω * exp (s * (g ω - expect μ g))) := by
    intro ω
    have hp := prodLaw_nonneg hμ ω
    split_ifs with h
    · have h1 : 1 ≤ exp (-(s * t)) * exp (s * (g ω - expect μ g)) := by
        rw [← exp_add]
        exact one_le_exp (by nlinarith)
      nlinarith
    · positivity
  calc ∑ ω, (if t ≤ g ω - expect μ g then prodLaw μ ω else 0)
      ≤ ∑ ω, exp (-(s * t)) * (prodLaw μ ω * exp (s * (g ω - expect μ g))) :=
        sum_le_sum fun ω _ => hpt ω
    _ = exp (-(s * t)) * expect μ (fun ω => exp (s * (g ω - expect μ g))) := by
        rw [← mul_sum]; rfl
    _ ≤ exp (-(s * t)) * exp (s ^ 2 * C / 8) :=
        mul_le_mul_of_nonneg_left (expect_exp_le hμ hg s) (exp_pos _).le
    _ = exp (-2 * t ^ 2 / C) := by
        rw [← exp_add]
        congr 1
        rw [hs]
        field_simp
        ring

/-- **McDiarmid's inequality**, lower tail: `Pr[E g - g ≥ t] ≤ e^{-2t² / ∑ c_i²}`. -/
theorem mcdiarmid_lower (hμ : ∀ i, IsLaw (μ i)) {c : ι → ℝ} {g : (∀ i, Ω i) → ℝ}
    (hg : BoundedDiff c g) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ω, (if t ≤ expect μ g - g ω then prodLaw μ ω else 0) ≤
      exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hng : BoundedDiff c (fun ω => -g ω) := fun i ω ω' h => by
    rw [show -g ω - -g ω' = -(g ω - g ω') by ring, abs_neg]
    exact hg i ω ω' h
  have := mcdiarmid_upper hμ hng ht
  rw [expect_neg] at this
  refine le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) this
  rw [show -g ω - -expect μ g = expect μ g - g ω by ring]

/-- **McDiarmid's inequality**, two-sided: `Pr[|g - E g| ≥ t] ≤ 2 e^{-2t² / ∑ c_i²}`. -/
theorem mcdiarmid (hμ : ∀ i, IsLaw (μ i)) {c : ι → ℝ} {g : (∀ i, Ω i) → ℝ}
    (hg : BoundedDiff c g) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ω, (if t ≤ |g ω - expect μ g| then prodLaw μ ω else 0) ≤
      2 * exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hpt : ∀ ω, (if t ≤ |g ω - expect μ g| then prodLaw μ ω else 0) ≤
      (if t ≤ g ω - expect μ g then prodLaw μ ω else 0) +
        (if t ≤ expect μ g - g ω then prodLaw μ ω else 0) := by
    intro ω
    have hp := prodLaw_nonneg hμ ω
    by_cases h : t ≤ |g ω - expect μ g|
    · rw [ite_eq_left h]
      rcases le_abs'.1 h with h' | h'
      · rw [ite_eq_left (by linarith : t ≤ expect μ g - g ω)]
        split_ifs <;> linarith
      · rw [ite_eq_left h']
        split_ifs <;> linarith
    · rw [ite_eq_right h]
      split_ifs <;> linarith
  calc _ ≤ ∑ ω, ((if t ≤ g ω - expect μ g then prodLaw μ ω else 0) +
        (if t ≤ expect μ g - g ω then prodLaw μ ω else 0)) := sum_le_sum fun ω _ => hpt ω
    _ = _ := sum_add_distrib
    _ ≤ exp (-2 * t ^ 2 / ∑ i, c i ^ 2) + exp (-2 * t ^ 2 / ∑ i, c i ^ 2) :=
        add_le_add (mcdiarmid_upper hμ hg ht) (mcdiarmid_lower hμ hg ht)
    _ = 2 * exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by ring

/-- A function whose values differ pairwise by at most `M` stays within `M` of its mean. -/
theorem abs_sub_expect_le (hμ : ∀ i, IsLaw (μ i)) {g : (∀ i, Ω i) → ℝ} {M : ℝ}
    (hg : ∀ ω ω', |g ω - g ω'| ≤ M) (ω : ∀ i, Ω i) : |g ω - expect μ g| ≤ M := by
  have e : g ω - expect μ g = ∑ ω', prodLaw μ ω' * (g ω - g ω') := by
    unfold expect
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_prodLaw hμ, one_mul]
  rw [e]
  calc |∑ ω', prodLaw μ ω' * (g ω - g ω')| ≤ ∑ ω', |prodLaw μ ω' * (g ω - g ω')| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω', prodLaw μ ω' * M := sum_le_sum fun ω' _ => by
        rw [abs_mul, abs_of_nonneg (prodLaw_nonneg hμ ω')]
        exact mul_le_mul_of_nonneg_left (hg ω ω') (prodLaw_nonneg hμ ω')
    _ = M := by rw [← sum_mul, sum_prodLaw hμ, one_mul]

/-- From a tail bound to the mean absolute deviation: if `|g - E g| ≤ M`, then
`E |g - E g| ≤ t + M · 2 e^{-2t² / ∑ c_i²}` for every `t ≥ 0`. -/
theorem expect_abs_sub_le (hμ : ∀ i, IsLaw (μ i)) {c : ι → ℝ} {g : (∀ i, Ω i) → ℝ}
    (hg : BoundedDiff c g) {M : ℝ} (hM : ∀ ω, |g ω - expect μ g| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    expect μ (fun ω => |g ω - expect μ g|) ≤ t + M * (2 * exp (-2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  have hpt : ∀ ω, prodLaw μ ω * |g ω - expect μ g| ≤
      t * prodLaw μ ω + M * (if t ≤ |g ω - expect μ g| then prodLaw μ ω else 0) := by
    intro ω
    have hp := prodLaw_nonneg hμ ω
    have hMω := hM ω
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hMω
    split_ifs with h
    · nlinarith
    · have h' := not_le.1 h
      nlinarith
  calc expect μ (fun ω => |g ω - expect μ g|)
      ≤ ∑ ω, (t * prodLaw μ ω + M * (if t ≤ |g ω - expect μ g| then prodLaw μ ω else 0)) :=
        sum_le_sum fun ω _ => hpt ω
    _ = t + M * ∑ ω, (if t ≤ |g ω - expect μ g| then prodLaw μ ω else 0) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_prodLaw hμ, mul_one]
    _ ≤ t + M * (2 * exp (-2 * t ^ 2 / ∑ i, c i ^ 2)) := by
        have hM0 : 0 ≤ M := by
          obtain ⟨ω⟩ : Nonempty (∀ i, Ω i) := by
            by_contra hne
            rw [not_nonempty_iff] at hne
            have := sum_prodLaw hμ
            rw [Fintype.sum_empty] at this
            exact zero_ne_one this
          exact (abs_nonneg _).trans (hM ω)
        exact add_le_add_right (mul_le_mul_of_nonneg_left (mcdiarmid hμ hg ht) hM0) t

end Product

end Irrev.Repl.Conc
