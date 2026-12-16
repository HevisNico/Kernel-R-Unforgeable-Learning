module

public import QuantSmallPoly
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! # Additive characters of `F^σ` and the small-bias Parseval bound

Section "Summing independent small-bias samples" of the note. We fix a nontrivial additive
character `ψ` of the finite field `F`; the characters of `F^σ` are `x ↦ ψ (c ⬝ᵥ x)`. We prove
orthogonality, Fourier inversion, Parseval, and the bound `E_U |H|^2 ≤ δ^2 E_U |f|^2` for
`H(y) = E_X f(y + X) - E_U f(U)` when `X` has bias at most `δ`. We also express the
nonzero test through characters. Probabilities are uniform over a finite index set. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset
open scoped BigOperators ComplexConjugate Classical

/-- Probability that a uniformly chosen index of the family `S` lands in `E`. -/
def prob {ι α : Type*} [Fintype ι] (S : ι → α) (E : Set α) : ℝ :=
  𝔼 i, E.indicator (fun _ => (1 : ℝ)) (S i)

/-- Probability of `E` under the uniform distribution on a finite type. -/
def probU {α : Type*} [Fintype α] (E : Set α) : ℝ := prob (id : α → α) E

theorem prob_nonneg {ι α : Type*} [Fintype ι] (S : ι → α) (E : Set α) : 0 ≤ prob S E :=
  expect_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem prob_le_one {ι α : Type*} [Fintype ι] (S : ι → α) (E : Set α) : prob S E ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [prob]
  · calc prob S E ≤ 𝔼 _i : ι, (1 : ℝ) :=
          expect_le_expect fun _ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
      _ = 1 := by simp

theorem prob_eq_card {ι α : Type*} [Fintype ι] (S : ι → α) (E : Set α) [DecidablePred (· ∈ E)] :
    prob S E = ((univ.filter fun i => S i ∈ E).card : ℝ) / Fintype.card ι := by
  rw [prob, Fintype.expect_eq_sum_div_card]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : S i ∈ E <;> simp [h]

theorem prob_compl {ι α : Type*} [Fintype ι] [Nonempty ι] (S : ι → α) (E : Set α) :
    prob S Eᶜ = 1 - prob S E := by
  have : ∀ i, Eᶜ.indicator (fun _ => (1 : ℝ)) (S i) = 1 - E.indicator (fun _ => (1 : ℝ)) (S i) := by
    intro i
    by_cases h : S i ∈ E <;> simp [h]
  simp only [prob, this, expect_sub_distrib]
  simp

variable {F : Type*} [Field F] [Fintype F]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The character `x ↦ ψ (c ⬝ᵥ x)` of `F^σ`. -/
def dotChar (ψ : AddChar F ℂ) (c : σ → F) : AddChar (σ → F) ℂ :=
  ψ.compAddMonoidHom (AddMonoidHom.mk' (fun x => c ⬝ᵥ x) (fun x y => dotProduct_add c x y))

omit [Fintype F] [DecidableEq σ] in
@[simp] theorem dotChar_apply (ψ : AddChar F ℂ) (c x : σ → F) : dotChar ψ c x = ψ (c ⬝ᵥ x) := rfl

omit [Fintype F] in
theorem dotChar_ne_one {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {c : σ → F} (hc : c ≠ 0) :
    dotChar ψ c ≠ 1 := by
  obtain ⟨u, hu⟩ := AddChar.ne_one_iff.mp hψ
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  refine AddChar.ne_one_iff.mpr ⟨Pi.single i (u / c i), ?_⟩
  simpa [dotProduct_single, mul_div_cancel₀ _ hi] using hu

/-- Orthogonality: `∑_x ψ(c ⬝ x)` is `q^|σ|` at `c = 0` and zero otherwise. -/
theorem sum_dotChar {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (c : σ → F) :
    ∑ x : σ → F, ψ (c ⬝ᵥ x) = if c = 0 then (Fintype.card (σ → F) : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp
  · have := AddChar.sum_eq_zero_of_ne_one (dotChar_ne_one hψ hc)
    simpa using this

theorem expect_dotChar {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (c : σ → F) :
    𝔼 x : σ → F, ψ (c ⬝ᵥ x) = if c = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_dotChar hψ]
  split_ifs
  · exact div_self (by simp)
  · simp

theorem sum_dotChar' {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (z : σ → F) :
    ∑ c : σ → F, ψ (c ⬝ᵥ z) = if z = 0 then (Fintype.card (σ → F) : ℂ) else 0 := by
  simp_rw [dotProduct_comm _ z]
  exact sum_dotChar hψ z

/-- Fourier coefficient of `f : F^σ → ℂ` at `c`. -/
def fourierCoeff (ψ : AddChar F ℂ) (f : (σ → F) → ℂ) (c : σ → F) : ℂ :=
  𝔼 y, f y * ψ (-(c ⬝ᵥ y))

omit [Fintype F] in
theorem psi_neg_mul_psi (ψ : AddChar F ℂ) (a b : F) : ψ (-b) * ψ a = ψ (a - b) := by
  rw [← AddChar.map_add_eq_mul, sub_eq_add_neg, add_comm]

/-- Fourier inversion on `F^σ`. -/
theorem fourier_inversion {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (f : (σ → F) → ℂ) (x : σ → F) :
    f x = ∑ c, fourierCoeff ψ f c * ψ (c ⬝ᵥ x) := by
  classical
  simp only [fourierCoeff, expect_mul, mul_assoc, psi_neg_mul_psi]
  rw [← expect_sum_comm]
  simp_rw [← Finset.mul_sum, ← dotProduct_sub, sum_dotChar' hψ, sub_eq_zero]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [mem_univ, ite_true]
  have : (Fintype.card (σ → F) : ℂ) ≠ 0 := by simp
  field_simp

/-- Parseval in the form needed: `E_y |∑_c a_c ψ(c ⬝ y)|^2 = ∑_c |a_c|^2`. -/
theorem expect_norm_sq_sum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a : (σ → F) → ℂ) :
    𝔼 y : σ → F, ‖∑ c, a c * ψ (c ⬝ᵥ y)‖ ^ 2 = ∑ c, ‖a c‖ ^ 2 := by
  classical
  have key : ∀ y : σ → F, ((‖∑ c, a c * ψ (c ⬝ᵥ y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ c, ∑ c', a c * conj (a c') * ψ ((c - c') ⬝ᵥ y) := by
    intro y
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [map_mul, ← AddChar.map_neg_eq_conj, sub_dotProduct, sub_eq_add_neg,
      AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect]
  simp_rw [key]
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm, ← Finset.mul_expect, expect_dotChar hψ, sub_eq_zero]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.mul_conj']

theorem parseval {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (f : (σ → F) → ℂ) :
    ∑ c, ‖fourierCoeff ψ f c‖ ^ 2 = 𝔼 y, ‖f y‖ ^ 2 := by
  rw [← expect_norm_sq_sum hψ]
  congr 1
  funext y
  rw [← fourier_inversion hψ]

/-- The key estimate of Viola's argument under uniform input: if every nontrivial character
has bias at most `δ` on the family `X`, then `E_y |E_i f(y + X_i) - E_v f(v)|^2 ≤ δ^2 E |f|^2`. -/
theorem expect_norm_sq_bias_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ι : Type*} [Fintype ι]
    [Nonempty ι] (X : ι → σ → F) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hX : ∀ c : σ → F, c ≠ 0 → ‖𝔼 i, ψ (c ⬝ᵥ X i)‖ ≤ δ) (f : (σ → F) → ℂ) :
    𝔼 y, ‖𝔼 i, f (y + X i) - 𝔼 v, f v‖ ^ 2 ≤ δ ^ 2 * 𝔼 y, ‖f y‖ ^ 2 := by
  classical
  set β : (σ → F) → ℂ := fun c => 𝔼 i, ψ (c ⬝ᵥ X i) - if c = 0 then 1 else 0 with hβ
  have hH : ∀ y, 𝔼 i, f (y + X i) - 𝔼 v, f v =
      ∑ c, (fourierCoeff ψ f c * β c) * ψ (c ⬝ᵥ y) := by
    intro y
    have h1 : 𝔼 i, f (y + X i) = ∑ c, fourierCoeff ψ f c * ψ (c ⬝ᵥ y) * 𝔼 i, ψ (c ⬝ᵥ X i) := by
      simp_rw [fourier_inversion hψ f (y + _), dotProduct_add, AddChar.map_add_eq_mul]
      rw [expect_sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_expect]
      ring_nf
    have h2 : 𝔼 v, f v = ∑ c, fourierCoeff ψ f c * ψ (c ⬝ᵥ y) * (if c = 0 then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
      simp [fourierCoeff]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hβ]
    ring
  simp_rw [hH]
  rw [expect_norm_sq_sum hψ, ← parseval hψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [norm_mul, mul_pow, mul_comm]
  have hb : ‖β c‖ ≤ δ := by
    by_cases hc : c = 0
    · subst hc
      simp [hβ, hδ0]
    · simpa [hβ, hc] using hX c hc
  gcongr

end Quant.Small
