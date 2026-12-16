module

public import LeakBiasLaw
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The other side of the truncation (§vector of consensus.tex, "The other side of the
truncation"): with `X(z) = Σ_j β_j z_j` and `B = Σ_j β_j²`, the actual read law gives
`Pr[X(Z) < B/2] ≤ 2 · 2^{-k}` whenever `2k ≤ t` and `B ≥ 192 k`.

* `transfer`: under the rank promise, every polynomial of real degree at most `t` has the same
  expectation under the actual law of `Z` (even for fixed `x`) and under the product law `ρ`.
* `mgf_rho`: the exponential moment `E_ρ e^{λ(X - B)} ≤ e^{2λ²B}`. This replaces the paper's
  Hoeffding bound `Pr_ρ[|X - B| ≥ v] ≤ 2e^{-v²/(2B)}` by an exponential moment with a worse
  constant, proved from the convexity of `exp` and `cosh v ≤ e^{v²/2}`.
* `moment_rho`: `E_ρ (X - B)^{2k} ≤ 2 (2k)! e^{2λ²B} / λ^{2k}`.
* `tail_actual`: the Chebyshev step on the `2k`-th moment under the actual law. -/
@[expose] public section
noncomputable section
namespace Leak.Bias
open Finset Exposure Leak.Vector
open scoped BigOperators Classical

/-! ### Products of independent coordinates -/

theorem expect_pi_prod {κ Y : Type} [Fintype κ] [Fintype Y] [Nonempty Y] (h : κ → Y → ℝ) :
    𝔼 y : κ → Y, ∏ k, h k (y k) = ∏ k, 𝔼 a, h k a := by
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum, Fintype.card_fun]
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ]
  push_cast; ring

section Moments
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] (S : System ι X U)

omit [Fintype ι] in
theorem marginal_nonneg (j : ι) (a : F) : 0 ≤ S.marginal j a :=
  expect_nonneg fun _ _ => by split_ifs <;> norm_num

theorem prodLaw_nonneg' (z : ι → F) : 0 ≤ S.prodLaw z :=
  prod_nonneg fun j _ => marginal_nonneg S j _

omit [Fintype ι] in
theorem sum_marginal (j : ι) : ∑ a, S.marginal j a = 1 := by
  rw [sum_F, marginal_eq, marginal_eq]
  simp only [Exposure.sign_zero, Leak.Vector.sign_one]; ring

omit [Fintype ι] in
theorem sum_marginal_sign (j : ι) : ∑ a, S.marginal j a * sign a = S.bias j := by
  rw [sum_F, marginal_eq, marginal_eq]
  simp only [Exposure.sign_zero, Leak.Vector.sign_one]; ring

omit [Fintype ι] in
theorem abs_bias_le (j : ι) : |S.bias j| ≤ 1 := by
  unfold System.bias
  refine (abs_expect_le _ _).trans ?_
  simp [abs_sign]

theorem sum_prodLaw' : ∑ z, S.prodLaw z = 1 := by
  unfold System.prodLaw
  rw [sum_prod_coord]
  exact prod_eq_one fun j _ => sum_marginal S j

/-- `E_ρ χ_s = ∏_{j ∈ s} β_j`. -/
theorem sum_prodLaw_chi (s : Finset ι) : ∑ z, S.prodLaw z * chi s z = ∏ j ∈ s, S.bias j := by
  have h : ∀ z : ι → F, S.prodLaw z * chi s z =
      ∏ j, S.marginal j (z j) * (if j ∈ s then sign (z j) else 1) := fun z => by
    rw [chi_eq_prod_ite, System.prodLaw, ← prod_mul_distrib]
  simp_rw [h]
  rw [sum_prod_coord (fun j a => S.marginal j a * (if j ∈ s then sign a else 1))]
  rw [show ∏ j ∈ s, S.bias j = ∏ j, if j ∈ s then S.bias j else 1 by
    rw [prod_ite_mem, univ_inter]]
  refine prod_congr rfl fun j _ => ?_
  split_ifs
  · exact sum_marginal_sign S j
  · simpa using sum_marginal S j

omit [Fintype ι] in
/-- Under the rank promise, the reads of a set of at most `t` positions are independent even
for a fixed index: `E_u χ_s(Z) = ∏_{j ∈ s} β_j` for every `x`. -/
theorem expect_read_chi [Fintype U] {t : ℕ} (hrank : RankPromise S.shift t) (s : Finset ι)
    (hs : s.card ≤ t) (x : X) : 𝔼 u, chi s (S.read x u) = ∏ j ∈ s, S.bias j := by
  set π : U →ₗ[F] (s → X) := LinearMap.pi (fun j : s => S.shift j) with hπ
  have hsurj : Function.Surjective π := hrank s hs
  have h1 : ∀ u, chi s (S.read x u) = ∏ j : s, sign (S.table j (x + π u j)) := fun u => by
    rw [chi, ← prod_coe_sort]; rfl
  simp_rw [h1]
  rw [expect_comp_onto π hsurj (fun y => ∏ j : s, sign (S.table j (x + y j)))]
  have h3 : ∀ j : s, 𝔼 y : X, sign (S.table j (x + y)) = S.bias j := fun j => by
    unfold System.bias
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have h2 := expect_pi_prod (fun (j : s) (y : X) => sign (S.table j (x + y)))
  simp only [h3] at h2
  rw [← prod_coe_sort s S.bias]
  convert h2 using 3

/-- `E_{x,u} P(Z) = E_ρ P` for every `P` of real degree at most `t`. -/
theorem transfer [Fintype U] {t : ℕ} (hrank : RankPromise S.shift t)
    {P : (ι → F) → ℝ} (hP : DegreeLE P t) :
    𝔼 x, 𝔼 u, P (S.read x u) = ∑ z, S.prodLaw z * P z := by
  obtain ⟨c, hc, hPc⟩ := hP
  simp_rw [hPc, expect_sum_comm, ← mul_expect, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : t < s.card
  · simp [hc s hs]
  · have : ∀ x, 𝔼 u, chi s (S.read x u) = ∏ j ∈ s, S.bias j := fun x =>
      expect_read_chi S hrank s (not_lt.1 hs) x
    simp_rw [this]
    rw [Fintype.expect_const, ← sum_prodLaw_chi S s, mul_sum]
    exact sum_congr rfl fun z _ => by ring

/-! ### Exponential moments under the product law -/

/-- Exponential moment of one centered read: `E e^{s(z - β)} ≤ e^{2s²}`. -/
theorem mgf_two_point (β s : ℝ) (hβ : |β| ≤ 1) :
    (1 + β) / 2 * Real.exp (s * (1 - β)) + (1 - β) / 2 * Real.exp (s * (-1 - β)) ≤
      Real.exp (2 * s ^ 2) := by
  set p := (1 + β) / 2
  set q := (1 - β) / 2
  have hp : 0 ≤ p := by rw [abs_le] at hβ; simp only [p]; linarith
  have hq : 0 ≤ q := by rw [abs_le] at hβ; simp only [q]; linarith
  have hpq : p + q = 1 := by simp only [p, q]; ring
  have hconv : Real.exp (-(s * β)) ≤ p * Real.exp (-s) + q * Real.exp s := by
    have := convexOn_exp.2 (Set.mem_univ (-s)) (Set.mem_univ s) hp hq hpq
    simp only [smul_eq_mul] at this
    convert this using 2
    simp only [p, q]; ring
  have e1 : Real.exp (s * (1 - β)) = Real.exp (-(s * β)) * Real.exp s := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (s * (-1 - β)) = Real.exp (-(s * β)) * Real.exp (-s) := by
    rw [← Real.exp_add]; ring_nf
  have hEE : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  set C := (Real.exp (2 * s) + Real.exp (-(2 * s))) / 2 with hC
  have hC1 : 1 ≤ C := by
    have h1 := Real.add_one_le_exp (2 * s)
    have h2 := Real.add_one_le_exp (-(2 * s))
    rw [hC]; linarith
  have hC2 : C ≤ Real.exp (2 * s ^ 2) := by
    have := Real.cosh_le_exp_half_sq (2 * s)
    rw [Real.cosh_eq] at this
    calc C ≤ Real.exp ((2 * s) ^ 2 / 2) := this
      _ = Real.exp (2 * s ^ 2) := by ring_nf
  have hE2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add]; ring_nf
  have hE2' : Real.exp (-(2 * s)) = Real.exp (-s) * Real.exp (-s) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 ≤ p * Real.exp s + q * Real.exp (-s) := by positivity
  calc (1 + β) / 2 * Real.exp (s * (1 - β)) + (1 - β) / 2 * Real.exp (s * (-1 - β))
      = Real.exp (-(s * β)) * (p * Real.exp s + q * Real.exp (-s)) := by
        rw [e1, e2]; ring
    _ ≤ (p * Real.exp (-s) + q * Real.exp s) * (p * Real.exp s + q * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_right hconv hpos
    _ = p ^ 2 + q ^ 2 + 2 * p * q * C := by
        rw [hC, hE2, hE2']
        linear_combination (p ^ 2 + q ^ 2) * hEE
    _ ≤ (p ^ 2 + q ^ 2) * C + 2 * p * q * C := by
        have : 0 ≤ p ^ 2 + q ^ 2 := by positivity
        nlinarith
    _ = (p + q) ^ 2 * C := by ring
    _ = C := by rw [hpq]; ring
    _ ≤ Real.exp (2 * s ^ 2) := hC2

/-- The centered sum `X - B = Σ_j β_j (z_j - β_j)`. -/
def dev (z : ι → F) : ℝ := ∑ j, S.bias j * (sign (z j) - S.bias j)

/-- `B = Σ_j β_j²`. -/
def bsq : ℝ := ∑ j, S.bias j ^ 2

theorem dev_eq (z : ι → F) : dev S z = ∑ j, S.bias j * sign (z j) - bsq S := by
  unfold dev bsq
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem bsq_nonneg : 0 ≤ bsq S := sum_nonneg fun _ _ => sq_nonneg _

/-- `E_ρ e^{λ(X - B)} ≤ e^{2λ²B}`. -/
theorem mgf_rho (lam : ℝ) :
    ∑ z, S.prodLaw z * Real.exp (lam * dev S z) ≤ Real.exp (2 * lam ^ 2 * bsq S) := by
  have h : ∀ z : ι → F, S.prodLaw z * Real.exp (lam * dev S z) =
      ∏ j, S.marginal j (z j) * Real.exp (lam * (S.bias j * (sign (z j) - S.bias j))) :=
    fun z => by
      rw [dev, mul_sum, Real.exp_sum, System.prodLaw, ← prod_mul_distrib]
  simp_rw [h]
  rw [sum_prod_coord (fun j a => S.marginal j a * Real.exp (lam * (S.bias j *
    (sign a - S.bias j)))), bsq, mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun j _ => sum_nonneg fun a _ =>
    mul_nonneg (marginal_nonneg S j a) (Real.exp_pos _).le) fun j _ => ?_
  rw [sum_F, marginal_eq, marginal_eq]
  simp only [Exposure.sign_zero, Leak.Vector.sign_one]
  have := mgf_two_point (S.bias j) (lam * S.bias j) (abs_bias_le S j)
  calc (1 + 1 * S.bias j) / 2 * Real.exp (lam * (S.bias j * (1 - S.bias j))) +
        (1 + -1 * S.bias j) / 2 * Real.exp (lam * (S.bias j * (-1 - S.bias j)))
      = (1 + S.bias j) / 2 * Real.exp (lam * S.bias j * (1 - S.bias j)) +
        (1 - S.bias j) / 2 * Real.exp (lam * S.bias j * (-1 - S.bias j)) := by ring_nf
    _ ≤ Real.exp (2 * (lam * S.bias j) ^ 2) := this
    _ = Real.exp (2 * lam ^ 2 * S.bias j ^ 2) := by ring_nf

/-- `y^{2k} ≤ (2k)! (e^{λy} + e^{-λy}) / λ^{2k}`. -/
theorem pow_le_exp_add (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    y ^ (2 * k) ≤ (2 * k).factorial * (Real.exp (lam * y) + Real.exp (-(lam * y))) /
      lam ^ (2 * k) := by
  have hf : (0:ℝ) < (2 * k).factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 := Real.pow_div_factorial_le_exp _ (mul_nonneg hlam.le (abs_nonneg y)) (2 * k)
  have h2 : Real.exp (lam * |y|) ≤ Real.exp (lam * y) + Real.exp (-(lam * y)) := by
    rcases abs_cases y with ⟨hy, -⟩ | ⟨hy, -⟩
    · rw [hy]; linarith [Real.exp_pos (-(lam * y))]
    · rw [hy, mul_neg]; linarith [Real.exp_pos (lam * y)]
  have h3 : (lam * |y|) ^ (2 * k) = lam ^ (2 * k) * y ^ (2 * k) := by
    rw [mul_pow]; congr 1; rw [pow_mul, sq_abs, ← pow_mul]
  rw [h3, div_le_iff₀ hf] at h1
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- `E_ρ (X - B)^{2k} ≤ 2 (2k)! e^{2λ²B} / λ^{2k}`. -/
theorem moment_rho (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∑ z, S.prodLaw z * dev S z ^ (2 * k) ≤
      2 * (2 * k).factorial * Real.exp (2 * lam ^ 2 * bsq S) / lam ^ (2 * k) := by
  have h1 : ∀ z, S.prodLaw z * dev S z ^ (2 * k) ≤
      (2 * k).factorial / lam ^ (2 * k) * (S.prodLaw z * Real.exp (lam * dev S z) +
        S.prodLaw z * Real.exp ((-lam) * dev S z)) := fun z => by
    have := pow_le_exp_add k hlam (dev S z)
    have hρ := prodLaw_nonneg' S z
    calc S.prodLaw z * dev S z ^ (2 * k)
        ≤ S.prodLaw z * ((2 * k).factorial * (Real.exp (lam * dev S z) +
            Real.exp (-(lam * dev S z))) / lam ^ (2 * k)) := mul_le_mul_of_nonneg_left this hρ
      _ = _ := by rw [neg_mul]; ring
  refine (sum_le_sum fun z _ => h1 z).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have h2 := mgf_rho S lam
  have h3 := mgf_rho S (-lam)
  rw [neg_sq] at h3
  have hc : 0 ≤ ((2 * k).factorial : ℝ) / lam ^ (2 * k) := by positivity
  calc ((2 * k).factorial : ℝ) / lam ^ (2 * k) * (∑ z, S.prodLaw z * Real.exp (lam * dev S z) +
        ∑ z, S.prodLaw z * Real.exp (-lam * dev S z))
      ≤ (2 * k).factorial / lam ^ (2 * k) * (Real.exp (2 * lam ^ 2 * bsq S) +
          Real.exp (2 * lam ^ 2 * bsq S)) := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hc
    _ = _ := by ring

/-! ### The tail under the actual law -/

theorem degree_dev : DegreeLE (dev S) 1 := by
  refine degree_congr (P := fun z => ∑ j, (S.bias j * chi {j} z + (-(S.bias j ^ 2))))
    (degree_sum _ _ fun j _ => degree_add (degree_term _ _ fun _ => by simp)
      (degree_const _ _)) fun z => ?_
  unfold dev
  refine sum_congr rfl fun j _ => ?_
  simp only [chi, prod_singleton]; ring

/-- Numerical step: with `λ² = k/(2B)` and `B ≥ 192 k`, the Chebyshev bound on the `2k`-th
moment is at most `2 · 2^{-k}`. -/
theorem moment_numeric {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 192 * k ≤ B) :
    2 * (2 * k).factorial * Real.exp (2 * Real.sqrt (k / (2 * B)) ^ 2 * B) /
        Real.sqrt (k / (2 * B)) ^ (2 * k) / (B / 2) ^ (2 * k) ≤ 2 * (1 / 2) ^ k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hB0 : 0 < B := by linarith
  have hl2 : Real.sqrt (k / (2 * B)) ^ 2 = k / (2 * B) := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (2 * Real.sqrt (k / (2 * B)) ^ 2 * B) = Real.exp 1 ^ k := by
    rw [hl2, ← Real.exp_nat_mul]; congr 1; field_simp
  have hlam : Real.sqrt (k / (2 * B)) ^ (2 * k) = (k / (2 * B)) ^ k := by rw [pow_mul, hl2]
  have hB2 : (B / 2) ^ (2 * k) = (B ^ 2 / 4) ^ k := by rw [pow_mul]; ring
  have hfact : ((2 * k).factorial : ℝ) ≤ (4 * (k:ℝ) ^ 2) ^ k := by
    have : (2 * k).factorial ≤ (2 * k) ^ (2 * k) := Nat.factorial_le_pow _
    calc ((2 * k).factorial : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ (2 * k) := by exact_mod_cast this
      _ = (4 * (k:ℝ) ^ 2) ^ k := by push_cast; rw [pow_mul]; ring
  rw [hexp, hlam, hB2]
  have hden : 0 < (k / (2 * B)) ^ k * (B ^ 2 / 4) ^ k := by positivity
  rw [div_div, div_le_iff₀ hden]
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hbase : 4 * (k:ℝ) ^ 2 * Real.exp 1 ≤ 1 / 2 * (k / (2 * B) * (B ^ 2 / 4)) := by
    have : k / (2 * B) * (B ^ 2 / 4) = k * B / 8 := by field_simp; ring
    rw [this]
    have : 4 * (k:ℝ) ^ 2 * Real.exp 1 ≤ 4 * k ^ 2 * 3 := by
      have : 0 ≤ 4 * (k:ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  calc 2 * ((2 * k).factorial : ℝ) * Real.exp 1 ^ k
      ≤ 2 * (4 * (k:ℝ) ^ 2) ^ k * Real.exp 1 ^ k := by gcongr
    _ = 2 * (4 * (k:ℝ) ^ 2 * Real.exp 1) ^ k := by rw [mul_pow]; ring
    _ ≤ 2 * (1 / 2 * (k / (2 * B) * (B ^ 2 / 4))) ^ k := by gcongr
    _ = 2 * (1 / 2) ^ k * ((k / (2 * B)) ^ k * (B ^ 2 / 4) ^ k) := by rw [mul_pow, mul_pow]; ring

/-- `Pr[X(Z) < B/2] ≤ 2 · 2^{-k}` under the actual law, when `2k ≤ t` and `B ≥ 192 k`. -/
theorem tail_actual [Fintype U] {t k : ℕ} (hrank : RankPromise S.shift t) (h2k : 2 * k ≤ t)
    (hB : 192 * k ≤ bsq S) :
    prob (fun x u => ¬ (bsq S / 2 ≤ ∑ j, S.bias j * sign (S.read x u j))) ≤ 2 * (1 / 2) ^ k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [prob_eq]
    have : ∀ x u, Leak.Vector.ind (¬ (bsq S / 2 ≤ ∑ j, S.bias j * sign (S.read x u j))) ≤ 1 := fun x u => by
      unfold Leak.Vector.ind; split_ifs <;> norm_num
    calc 𝔼 x, 𝔼 u, Leak.Vector.ind (¬ (bsq S / 2 ≤ ∑ j, S.bias j * sign (S.read x u j)))
        ≤ 𝔼 x : X, 𝔼 u : U, (1:ℝ) :=
          expect_le_expect fun x _ => expect_le_expect fun u _ => this x u
      _ ≤ 2 * (1 / 2) ^ 0 := by simp
  have hk1 : 1 ≤ k := hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  set B := bsq S with hBdef
  have hB0 : 0 < B := by linarith
  have hB2 : 0 < (B / 2) ^ (2 * k) := by positivity
  have hpt : ∀ z : ι → F, Leak.Vector.ind (¬ (B / 2 ≤ ∑ j, S.bias j * sign (z j))) ≤
      dev S z ^ (2 * k) / (B / 2) ^ (2 * k) := fun z => by
    unfold Leak.Vector.ind
    by_cases h : B / 2 ≤ ∑ j, S.bias j * sign (z j)
    · simp only [h, not_true_eq_false, ite_false]
      exact div_nonneg (by rw [pow_mul]; positivity) hB2.le
    · simp only [h, not_false_eq_true, ite_true]
      rw [le_div_iff₀ hB2, one_mul]
      have hd : B / 2 ≤ |dev S z| := by
        rw [dev_eq]; push Not at h
        rw [abs_of_neg (by linarith)]; linarith
      calc (B / 2) ^ (2 * k) ≤ |dev S z| ^ (2 * k) :=
            pow_le_pow_left₀ (by positivity) hd _
        _ = dev S z ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  have hdeg : DegreeLE (fun z => dev S z ^ (2 * k)) t :=
    degree_mono (by simpa using degree_pow (degree_dev S) (2 * k)) h2k
  have htr := transfer S hrank hdeg
  rw [prob_eq]
  calc 𝔼 x, 𝔼 u, Leak.Vector.ind (¬ (B / 2 ≤ ∑ j, S.bias j * sign (S.read x u j)))
      ≤ 𝔼 x, 𝔼 u, dev S (S.read x u) ^ (2 * k) / (B / 2) ^ (2 * k) :=
        expect_le_expect fun x _ => expect_le_expect fun u _ => hpt _
    _ = (∑ z, S.prodLaw z * dev S z ^ (2 * k)) / (B / 2) ^ (2 * k) := by
        rw [← htr]; simp_rw [← expect_div]
    _ ≤ 2 * (2 * k).factorial * Real.exp (2 * Real.sqrt (k / (2 * B)) ^ 2 * B) /
          Real.sqrt (k / (2 * B)) ^ (2 * k) / (B / 2) ^ (2 * k) := by
        gcongr
        exact moment_rho S k (Real.sqrt_pos.2 (by positivity))
    _ ≤ 2 * (1 / 2) ^ k := moment_numeric hk1 hB

end Moments

end Leak.Bias
