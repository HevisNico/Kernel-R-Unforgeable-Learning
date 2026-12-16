module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Ingredients of the common truncation for biased reads

Self-contained pieces of the section "A common truncation for biased reads" of the paper on one-bit
leakage from shifted tables (the full truncation (eq:spliterr) is not formalized here).

* `read_local`: `z = β + a ψ(z)` and `z ψ(z) = a - β ψ(z)` for a sign `z`.
* `density_chi_psi`: `p χ ψ_S = ∏_{j ∈ S} a_j ∏_{j ∉ S} (z_j + β_j)`, so `Q = pU` has ordinary
  degree at most `m`.
* `cube_tail`: `ν(∑ β_j z_j ≥ B/2) ≤ e^{-B/8}` under the uniform law on signs.
* `sum_sq_cube_le`, `two_le_one`: `‖Q‖₂³ ≤ ‖Q‖₁‖Q‖₄²`, hence `‖Q‖₂ ≤ K‖Q‖₁` from
  `‖Q‖₄² ≤ K‖Q‖₂²`; `trunc_le`: `‖1_G Q‖₁ ≤ ν(G)^{1/2}‖Q‖₂`.
* `small_bias_constants`, `large_bias_constants`: the numerical claims of both cases. -/

@[expose] public section
noncomputable section

open Finset Real
open scoped BigOperators

namespace Leak.Codes

/-! ### The local algebra of a biased read -/

/-- `z = β + a ψ(z)` and `z ψ(z) = a - β ψ(z)` for a sign `z`, `a = √(1-β²)`,
`ψ(z) = (z - β)/a`. -/
theorem read_local (β z : ℝ) (hz : z = 1 ∨ z = -1) (hβ : β ^ 2 < 1) :
    z = β + Real.sqrt (1 - β ^ 2) * ((z - β) / Real.sqrt (1 - β ^ 2)) ∧
    z * ((z - β) / Real.sqrt (1 - β ^ 2))
      = Real.sqrt (1 - β ^ 2) - β * ((z - β) / Real.sqrt (1 - β ^ 2)) := by
  have ha : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have ha2 : Real.sqrt (1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (by linarith)
  have hz2 : z ^ 2 = 1 := by rcases hz with h | h <;> rw [h] <;> norm_num
  constructor
  · field_simp; ring
  · field_simp
    nlinarith [ha2, hz2]

/-- `p χ ψ_S = ∏_{j ∈ S} a_j ∏_{j ∉ S} (z_j + β_j)` on the sign cube, where
`p(z) = ∏_j (1 + β_j z_j)` is the density of the product law `ρ` relative to the uniform law. -/
theorem density_chi_psi {b : ℕ} (β z : Fin b → ℝ) (hz : ∀ j, z j = 1 ∨ z j = -1)
    (hβ : ∀ j, β j ^ 2 < 1) (S : Finset (Fin b)) :
    (∏ j, (1 + β j * z j)) * (∏ j, z j) * ∏ j ∈ S, ((z j - β j) / Real.sqrt (1 - β j ^ 2))
      = (∏ j ∈ S, Real.sqrt (1 - β j ^ 2)) * ∏ j ∈ Sᶜ, (z j + β j) := by
  have hloc : ∀ j, (1 + β j * z j) * z j = z j + β j := by
    intro j
    have hz2 : z j ^ 2 = 1 := by rcases hz j with h | h <;> rw [h] <;> norm_num
    linear_combination (β j) * hz2
  have hin : ∀ j, (z j + β j) * ((z j - β j) / Real.sqrt (1 - β j ^ 2))
      = Real.sqrt (1 - β j ^ 2) := by
    intro j
    have ha : 0 < Real.sqrt (1 - β j ^ 2) := Real.sqrt_pos.mpr (by linarith [hβ j])
    have ha2 : Real.sqrt (1 - β j ^ 2) ^ 2 = 1 - β j ^ 2 := Real.sq_sqrt (by linarith [hβ j])
    have hz2 : z j ^ 2 = 1 := by rcases hz j with h | h <;> rw [h] <;> norm_num
    field_simp
    nlinarith [ha2, hz2]
  rw [← Finset.prod_mul_distrib]
  simp_rw [hloc]
  rw [← Finset.prod_mul_prod_compl S (fun j => z j + β j), mul_right_comm,
    ← Finset.prod_mul_distrib]
  simp_rw [hin]

/-! ### Exponential moments under the uniform law on signs -/

/-- The sign of a bit. -/
def sgn (c : Bool) : ℝ := if c then 1 else -1

/-- `ν(∑_j β_j z_j ≥ B/2) ≤ e^{-B/8}`, `B = ∑ β_j²`, under the uniform law `ν` on signs
(from `cosh v ≤ e^{v²/2}`). -/
theorem cube_tail {b : ℕ} (β : Fin b → ℝ) :
    ((univ.filter (fun z : Fin b → Bool =>
        (∑ j, β j ^ 2) / 2 ≤ ∑ j, β j * sgn (z j))).card : ℝ)
      ≤ 2 ^ b * Real.exp (-(∑ j, β j ^ 2) / 8) := by
  set B := ∑ j, β j ^ 2 with hB
  have h1 : ((univ.filter (fun z : Fin b → Bool => B / 2 ≤ ∑ j, β j * sgn (z j))).card : ℝ)
      ≤ ∑ z : Fin b → Bool, Real.exp ((∑ j, β j * sgn (z j)) / 2 - B / 4) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro z _
    split_ifs with h
    · rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; linarith
    · exact (Real.exp_pos _).le
  have h2 : ∑ z : Fin b → Bool, Real.exp ((∑ j, β j * sgn (z j)) / 2 - B / 4)
      = Real.exp (-B / 4) * ∏ j, (2 * Real.cosh (β j / 2)) := by
    have : ∀ z : Fin b → Bool, Real.exp ((∑ j, β j * sgn (z j)) / 2 - B / 4)
        = Real.exp (-B / 4) * ∏ j, Real.exp (β j * sgn (z j) / 2) := by
      intro z
      rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_div]
      ring_nf
    simp_rw [this]
    have hps : ∑ z : Fin b → Bool, ∏ j, Real.exp (β j * sgn (z j) / 2)
        = ∏ j, ∑ c : Bool, Real.exp (β j * sgn c / 2) :=
      (Fintype.prod_sum (fun j (c : Bool) => Real.exp (β j * sgn c / 2))).symm
    rw [← Finset.mul_sum, hps]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [sgn]
    norm_num
    ring_nf
  have h3 : ∏ j, (2 * Real.cosh (β j / 2)) ≤ 2 ^ b * Real.exp (B / 8) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hB,
      Finset.sum_div, Real.exp_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le)
    intro j _
    have := Real.cosh_le_exp_half_sq (β j / 2)
    calc Real.cosh (β j / 2) ≤ Real.exp ((β j / 2) ^ 2 / 2) := this
      _ = Real.exp (β j ^ 2 / 8) := by ring_nf
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ Real.exp (-B / 4) * (2 ^ b * Real.exp (B / 8)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 2 ^ b * Real.exp (-B / 8) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-! ### Norm comparisons on a finite probability space -/

/-- `‖Q‖₂³ ≤ ‖Q‖₁ ‖Q‖₄²`, in the form `(∑ Q²)³ ≤ (∑ |Q|)² ∑ Q⁴`. -/
theorem sum_sq_cube_le {ι : Type*} (s : Finset ι) (Q : ι → ℝ) :
    (∑ i ∈ s, Q i ^ 2) ^ 3 ≤ (∑ i ∈ s, |Q i|) ^ 2 * ∑ i ∈ s, Q i ^ 4 := by
  have h1 : (∑ i ∈ s, Q i ^ 2) ^ 2 ≤ (∑ i ∈ s, |Q i|) * ∑ i ∈ s, |Q i| ^ 3 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt |Q i|)
      (fun i => Real.sqrt |Q i| * |Q i|)
    have e1 : ∀ i, Real.sqrt |Q i| * (Real.sqrt |Q i| * |Q i|) = Q i ^ 2 := by
      intro i
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have e2 : ∀ i, Real.sqrt |Q i| ^ 2 = |Q i| := fun i => Real.sq_sqrt (abs_nonneg _)
    have e3 : ∀ i, (Real.sqrt |Q i| * |Q i|) ^ 2 = |Q i| ^ 3 := by
      intro i; rw [mul_pow, e2]; ring
    simp only [e1, e2, e3] at this
    exact this
  have h2 : (∑ i ∈ s, |Q i| ^ 3) ^ 2 ≤ (∑ i ∈ s, Q i ^ 2) * ∑ i ∈ s, Q i ^ 4 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |Q i|) (fun i => Q i ^ 2)
    have e1 : ∀ i, |Q i| * Q i ^ 2 = |Q i| ^ 3 := by
      intro i; rw [← sq_abs (Q i)]; ring
    simp only [e1, sq_abs, ← pow_mul] at this
    exact this
  have hA : 0 ≤ ∑ i ∈ s, Q i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB : 0 ≤ ∑ i ∈ s, |Q i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hC : 0 ≤ ∑ i ∈ s, |Q i| ^ 3 := Finset.sum_nonneg (fun i _ => by positivity)
  rcases hA.lt_or_eq with hpos | hzero
  · have h4 : (∑ i ∈ s, Q i ^ 2) ^ 4 ≤
        (∑ i ∈ s, |Q i|) ^ 2 * ((∑ i ∈ s, Q i ^ 2) * ∑ i ∈ s, Q i ^ 4) := by
      calc (∑ i ∈ s, Q i ^ 2) ^ 4 = ((∑ i ∈ s, Q i ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ i ∈ s, |Q i|) * ∑ i ∈ s, |Q i| ^ 3) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (∑ i ∈ s, |Q i|) ^ 2 * (∑ i ∈ s, |Q i| ^ 3) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have : (∑ i ∈ s, Q i ^ 2) * (∑ i ∈ s, Q i ^ 2) ^ 3 ≤
        (∑ i ∈ s, Q i ^ 2) * ((∑ i ∈ s, |Q i|) ^ 2 * ∑ i ∈ s, Q i ^ 4) := by
      calc _ = (∑ i ∈ s, Q i ^ 2) ^ 4 := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hpos
  · rw [← hzero]
    have : 0 ≤ ∑ i ∈ s, Q i ^ 4 := Finset.sum_nonneg (fun i _ => by positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- If `‖Q‖₄² ≤ K ‖Q‖₂²` under the uniform law on a finite set, then `‖Q‖₂ ≤ K ‖Q‖₁`
(the step `‖Q‖₂ ≤ 3^m ‖Q‖₁` of the large-bias case). -/
theorem two_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Q : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h4 : 𝔼 x, Q x ^ 4 ≤ K ^ 2 * (𝔼 x, Q x ^ 2) ^ 2) :
    Real.sqrt (𝔼 x, Q x ^ 2) ≤ K * 𝔼 x, |Q x| := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hcube : (𝔼 x, Q x ^ 2) ^ 3 ≤ (𝔼 x, |Q x|) ^ 2 * 𝔼 x, Q x ^ 4 := by
    have := sum_sq_cube_le univ Q
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
    rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ i, Q i ^ 2) ^ 3 * ((Fintype.card Ω : ℝ) ^ 2 * Fintype.card Ω)
        ≤ (∑ i, |Q i|) ^ 2 * (∑ i, Q i ^ 4) * ((Fintype.card Ω : ℝ) ^ 2 * Fintype.card Ω) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have hA : 0 ≤ 𝔼 x, Q x ^ 2 := Finset.expect_nonneg (fun i _ => sq_nonneg _)
  have hB : 0 ≤ 𝔼 x, |Q x| := Finset.expect_nonneg (fun i _ => abs_nonneg _)
  rcases hA.lt_or_eq with hpos | hzero
  · have : (𝔼 x, Q x ^ 2) ^ 2 * 𝔼 x, Q x ^ 2 ≤ (𝔼 x, Q x ^ 2) ^ 2 * (K * 𝔼 x, |Q x|) ^ 2 := by
      calc (𝔼 x, Q x ^ 2) ^ 2 * 𝔼 x, Q x ^ 2 = (𝔼 x, Q x ^ 2) ^ 3 := by ring
        _ ≤ (𝔼 x, |Q x|) ^ 2 * 𝔼 x, Q x ^ 4 := hcube
        _ ≤ (𝔼 x, |Q x|) ^ 2 * (K ^ 2 * (𝔼 x, Q x ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_left this (by positivity)
    rw [← Real.sqrt_sq (mul_nonneg hK hB)]
    exact Real.sqrt_le_sqrt h2
  · rw [← hzero, Real.sqrt_zero]; positivity

/-- Truncation by Cauchy–Schwarz: `E |1_G Q| ≤ ν(G)^{1/2} ‖Q‖₂`. -/
theorem trunc_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (G : Ω → Prop) [DecidablePred G]
    (Q : Ω → ℝ) :
    𝔼 x, (if G x then |Q x| else 0)
      ≤ Real.sqrt (𝔼 x, (if G x then (1 : ℝ) else 0)) * Real.sqrt (𝔼 x, Q x ^ 2) := by
  rw [← Real.sqrt_mul (Finset.expect_nonneg (fun i _ => by split_ifs <;> norm_num))]
  apply Real.le_sqrt_of_sq_le
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => if G x then (1 : ℝ) else 0)
    (fun x => |Q x|)
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
  have e1 : ∀ x, (if G x then (1 : ℝ) else 0) * |Q x| = if G x then |Q x| else 0 := by
    intro x; split_ifs <;> simp
  have e2 : ∀ x, (if G x then (1 : ℝ) else 0) ^ 2 = if G x then 1 else 0 := by
    intro x; split_ifs <;> simp
  simp only [e1, e2, sq_abs] at this
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right this (by positivity)

/-! ### Numerical constants of the truncation -/

/-- Small total bias: `2(m + B) ≤ 66 m` when `B ≤ 32 m`, and `66 m/(M+1) < 1/2` for
`m = ⌊t/2048⌋`, `M = ⌊t/10⌋`. -/
theorem small_bias_constants (t : ℕ) (B : ℝ) (hB : B ≤ 32 * (t / 2048 : ℕ)) :
    2 * (((t / 2048 : ℕ) : ℝ) + B) ≤ 66 * (t / 2048 : ℕ) ∧
      66 * ((t / 2048 : ℕ) : ℝ) < 1 / 2 * ((t / 10 : ℕ) + 1) := by
  constructor
  · linarith
  · have : 132 * (t / 2048) < t / 10 + 1 := by omega
    have : (132 : ℝ) * ((t / 2048 : ℕ) : ℝ) < ((t / 10 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith

/-- Large total bias: with `B ≥ 32 m`, `m ≥ 1`, the moment bound
`2 (2B)^m m! / (B/2)^{2m} ≤ 2 (8m/B)^m ≤ 2 · 4^{-m}` and `e^{-B/16} 3^m ≤ (3/e²)^m`. -/
theorem large_bias_constants (m : ℕ) (hm : 1 ≤ m) (B : ℝ) (hB : 32 * m ≤ B) :
    2 * (2 * B) ^ m * (m.factorial : ℝ) / (B / 2) ^ (2 * m) ≤ 2 * (8 * m / B) ^ m ∧
      2 * (8 * m / B) ^ m ≤ 2 * (1 / 4) ^ m ∧
      Real.exp (-B / 16) * 3 ^ m ≤ (3 * Real.exp (-2)) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB0 : 0 < B := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hfact : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    rw [div_le_iff₀ (by positivity)]
    calc 2 * (2 * B) ^ m * (m.factorial : ℝ) ≤ 2 * (2 * B) ^ m * (m : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hfact (by positivity)
      _ = 2 * (2 * B * m) ^ m := by rw [mul_pow (2 * B)]; ring
      _ = 2 * ((8 * m / B) * (B / 2) ^ 2) ^ m := by
          rw [show (8 * m / B) * (B / 2) ^ 2 = 2 * B * m by field_simp; ring]
      _ = 2 * (8 * m / B) ^ m * (B / 2) ^ (2 * m) := by rw [mul_pow, pow_mul]; ring
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hB0]; linarith
  · rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have : (32 : ℝ) * m ≤ B := hB
    linarith

end Leak.Codes
