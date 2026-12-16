module

public import QuantSmallBias

/-! # The bounded-field case of Theorem `sampler`

Section "The bounded-field case" of the note. Put `t` minimal with `q^t ≥ C/η` and
`r = max(0, d - t)`. For an `n × r` matrix `A`, `M_A(x) = ∑_{t ∈ F^r} g(x + A t)` has degree at
most `s = (q-1) t + a` by Lemma `mom`, and `Pr_A[M_A(x) ≠ g(x)] ≤ (q^r - 1) C q^{-d} ≤ η` for
every fixed `x`. Averaging over `A`, any list that passes the nonzero test of all polynomials of
degree at most `s` to within `η` samples `g` to within `3 η`. The list is the sum of `s`
independent copies of the AGHP family over an extension of size `q^m ≥ n/δ`,
`δ = (η/5)^(2^(s-1))`. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset
open scoped BigOperators Classical

universe u

variable {F : Type*} [Field F] [Fintype F]

/-- The sampling property of Theorem `sampler` for a list `S` (indexed by `ι`, uniform index):
simultaneously for all `d` and all `g` of degree at most `(q-1) d + a` with
`Pr[g(U) ≠ 0] ≤ C q^{-d}`, the two nonzero probabilities differ by at most `ε`. -/
def SamplerProp {n : ℕ} {ι : Type*} [Fintype ι] (C : ℝ) (a : ℕ) (ε : ℝ) (S : ι → Fin n → F) :
    Prop :=
  ∀ (d : ℕ) (g : (Fin n → F) → F), IsPolyFn ((Fintype.card F - 1) * d + a) g →
    probU {x | g x ≠ 0} ≤ C / (Fintype.card F : ℝ) ^ d →
    |prob S {x | g x ≠ 0} - probU {x | g x ≠ 0}| ≤ ε

/-- Real indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem indicator_eq_ind {α : Type*} (E : Set α) (z : α) :
    E.indicator (fun _ => (1 : ℝ)) z = ind (z ∈ E) := by
  unfold ind
  by_cases h : z ∈ E <;> simp [h]

theorem prob_eq_expect_ind {ι α : Type*} [Fintype ι] (S : ι → α) (p : α → Prop) :
    prob S {x | p x} = 𝔼 i, ind (p (S i)) := by
  simp only [prob, indicator_eq_ind, Set.mem_ofPred_eq]

/-- The parametrization `x + A t`, with `A` given by its `r` columns. -/
def param {n r : ℕ} (A : Fin r → Fin n → F) (x : Fin n → F) (t : Fin r → F) : Fin n → F :=
  x + ∑ j, t j • A j

omit [Fintype F] in
theorem param_zero {n r : ℕ} (A : Fin r → Fin n → F) (x : Fin n → F) : param A x 0 = x := by
  simp [param]

omit [Fintype F] in
theorem param_add_single {n r : ℕ} (A : Fin r → Fin n → F) (x : Fin n → F) (t : Fin r → F)
    (j₀ : Fin r) (w : Fin n → F) :
    param (A + Pi.single j₀ w) x t = param A x t + t j₀ • w := by
  simp only [param, Pi.add_apply, smul_add, Finset.sum_add_distrib, add_assoc]
  congr 2
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- For `t ≠ 0`, the point `x + A t` is uniform when `A` is uniform. -/
theorem expect_param {n r : ℕ} {t : Fin r → F} (ht : t ≠ 0) (x : Fin n → F)
    (φ : (Fin n → F) → ℝ) : 𝔼 A : Fin r → Fin n → F, φ (param A x t) = 𝔼 y, φ y := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ht
  have hs : t j₀ ≠ 0 := hj₀
  have shift : ∀ w : Fin n → F,
      𝔼 A : Fin r → Fin n → F, φ (param A x t + t j₀ • w) = 𝔼 A, φ (param A x t) :=
    fun w => Fintype.expect_equiv (Equiv.addRight (Pi.single j₀ w)) _ _ fun A => by
      simp [param_add_single]
  have line : ∀ c : Fin n → F, 𝔼 w : Fin n → F, φ (c + t j₀ • w) = 𝔼 y, φ y := by
    intro c
    refine Fintype.expect_bijective (fun w => c + t j₀ • w) ?_ _ _ fun _ => rfl
    refine (Finite.injective_iff_bijective).mp fun w w' h => ?_
    exact smul_right_injective _ hs (add_left_cancel h)
  calc 𝔼 A : Fin r → Fin n → F, φ (param A x t)
      = 𝔼 w : Fin n → F, 𝔼 A : Fin r → Fin n → F, φ (param A x t + t j₀ • w) := by
        simp_rw [shift]
        rw [Fintype.expect_const]
    _ = 𝔼 A : Fin r → Fin n → F, 𝔼 w : Fin n → F, φ (param A x t + t j₀ • w) := expect_comm _ _ _
    _ = 𝔼 y, φ y := by
        simp_rw [line]
        rw [Fintype.expect_const]

/-- `M_A(x) = ∑_t g(x + A t)`. -/
def sumParam {n r : ℕ} (g : (Fin n → F) → F) (A : Fin r → Fin n → F) (x : Fin n → F) : F :=
  ∑ t : Fin r → F, g (param A x t)

/-- Pointwise bound: `E_A [M_A(x) ≠ g(x)] ≤ (q^r - 1) Pr[g(U) ≠ 0]`. -/
theorem expect_sumParam_ne {n r : ℕ} (g : (Fin n → F) → F) (x : Fin n → F) :
    𝔼 A : Fin r → Fin n → F, ind (sumParam g A x ≠ g x) ≤
      ((Fintype.card F : ℝ) ^ r - 1) * probU {y | g y ≠ 0} := by
  have hpt : ∀ A : Fin r → Fin n → F, ind (sumParam g A x ≠ g x) ≤
      ∑ t ∈ univ.erase 0, ind (g (param A x t) ≠ 0) := by
    intro A
    by_cases h : sumParam g A x ≠ g x
    · have hsplit : sumParam g A x = g x + ∑ t ∈ univ.erase 0, g (param A x t) := by
        rw [sumParam, ← Finset.add_sum_erase _ _ (mem_univ 0), param_zero]
      have hne : ∑ t ∈ univ.erase 0, g (param A x t) ≠ 0 := by
        intro h0
        rw [h0, add_zero] at hsplit
        exact h hsplit
      obtain ⟨t, ht, hgt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      calc ind (sumParam g A x ≠ g x) ≤ 1 := ind_le_one _
        _ = ind (g (param A x t) ≠ 0) := by simp [ind, hgt]
        _ ≤ ∑ t ∈ univ.erase 0, ind (g (param A x t) ≠ 0) :=
            Finset.single_le_sum (f := fun t => ind (g (param A x t) ≠ 0))
              (fun t _ => ind_nonneg _) ht
    · rw [show ind (sumParam g A x ≠ g x) = 0 by simp [ind, h]]
      exact Finset.sum_nonneg fun t _ => ind_nonneg _
  calc 𝔼 A : Fin r → Fin n → F, ind (sumParam g A x ≠ g x)
      ≤ 𝔼 A : Fin r → Fin n → F, ∑ t ∈ univ.erase 0, ind (g (param A x t) ≠ 0) :=
        expect_le_expect fun A _ => hpt A
    _ = ∑ t ∈ univ.erase (0 : Fin r → F), 𝔼 A : Fin r → Fin n → F, ind (g (param A x t) ≠ 0) :=
        expect_sum_comm _ _ _
    _ = ∑ _t ∈ univ.erase (0 : Fin r → F), probU {y | g y ≠ 0} := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [expect_param (Finset.ne_of_mem_erase ht) x (fun y => ind (g y ≠ 0)), probU,
          prob_eq_expect_ind]
        rfl
    _ = ((Fintype.card F : ℝ) ^ r - 1) * probU {y | g y ≠ 0} := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
          nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
        have h1 : 1 ≤ Fintype.card F ^ r := Nat.one_le_pow _ _ Fintype.card_pos
        push_cast [h1]
        ring

/-- Replacing `g` by `M_A` inside the nonzero test costs the pointwise disagreement. -/
theorem abs_prob_sub_expect_le {n r : ℕ} {κ : Type*} [Fintype κ] (Y : κ → Fin n → F)
    (g : (Fin n → F) → F) {η : ℝ}
    (hpt : ∀ x, 𝔼 A : Fin r → Fin n → F, ind (sumParam g A x ≠ g x) ≤ η) (hη : 0 ≤ η) :
    |prob Y {x | g x ≠ 0} - 𝔼 A : Fin r → Fin n → F, prob Y {x | sumParam g A x ≠ 0}| ≤ η := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [prob, hη]
  simp only [prob_eq_expect_ind]
  have e1 : 𝔼 i, ind (g (Y i) ≠ 0) = 𝔼 _A : Fin r → Fin n → F, 𝔼 i, ind (g (Y i) ≠ 0) :=
    (Fintype.expect_const _).symm
  rw [e1, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  calc 𝔼 A : Fin r → Fin n → F, |𝔼 i, ind (g (Y i) ≠ 0) - 𝔼 i, ind (sumParam g A (Y i) ≠ 0)|
      ≤ 𝔼 A : Fin r → Fin n → F, 𝔼 i, ind (sumParam g A (Y i) ≠ g (Y i)) := by
        refine expect_le_expect fun A _ => ?_
        rw [← expect_sub_distrib]
        refine (abs_expect_le _ _).trans (expect_le_expect fun i _ => ?_)
        unfold ind
        by_cases h1 : g (Y i) = 0 <;> by_cases h2 : sumParam g A (Y i) = 0 <;>
          by_cases h3 : sumParam g A (Y i) = g (Y i) <;> simp_all
    _ = 𝔼 i, 𝔼 A : Fin r → Fin n → F, ind (sumParam g A (Y i) ≠ g (Y i)) := expect_comm _ _ _
    _ ≤ 𝔼 _i : κ, η := expect_le_expect fun i _ => hpt (Y i)
    _ = η := Fintype.expect_const η

/-- The reduction of the bounded-field case: a list passing the nonzero test of every polynomial
of degree at most `(q-1) t + a` to within `η`, where `C ≤ η q^t`, has the sampling property with
error `3 η`. -/
theorem samplerProp_of_lowDegree {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : ι → Fin n → F} {C η : ℝ} (hC : 0 ≤ C) {a t : ℕ}
    (ht : C ≤ η * (Fintype.card F : ℝ) ^ t)
    (hS : ∀ P : (Fin n → F) → F, IsPolyFn ((Fintype.card F - 1) * t + a) P →
      |prob S {x | P x ≠ 0} - probU {x | P x ≠ 0}| ≤ η) :
    SamplerProp C a (3 * η) S := by
  intro d g hg hprob
  set q := Fintype.card F
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hη : 0 ≤ η := by
    have : 0 ≤ η * (q : ℝ) ^ t := hC.trans ht
    exact nonneg_of_mul_nonneg_left this (by positivity)
  set r := d - t
  -- the degree of `M_A`
  have hdeg : ∀ A : Fin r → Fin n → F, IsPolyFn ((q - 1) * t + a) (sumParam g A) := by
    intro A
    have := lemma_mom hg A (w := fun _ => (1 : F)) (e := 0) (IsPolyFn.const 1)
    simp only [one_mul, add_zero] at this
    refine this.mono ?_
    have : d - r ≤ t := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) a
  -- the pointwise disagreement
  have hpt : ∀ x, 𝔼 A : Fin r → Fin n → F, ind (sumParam g A x ≠ g x) ≤ η := by
    intro x
    refine (expect_sumParam_ne g x).trans ?_
    rcases Nat.eq_zero_or_pos r with hr | hr
    · rw [hr, pow_zero, sub_self, zero_mul]
      exact hη
    · have hdr : d = r + t := by omega
      calc ((q : ℝ) ^ r - 1) * probU {y | g y ≠ 0} ≤ (q : ℝ) ^ r * (C / (q : ℝ) ^ d) := by
            refine mul_le_mul (by linarith) hprob (prob_nonneg _ _) (by positivity)
        _ = C / (q : ℝ) ^ t := by
            rw [hdr, pow_add]
            field_simp
        _ ≤ η := by
            rw [div_le_iff₀ (by positivity)]
            exact ht
  have h1 := abs_prob_sub_expect_le S g hpt hη
  have h2 := abs_prob_sub_expect_le (id : (Fin n → F) → Fin n → F) g hpt hη
  have h3 : |𝔼 A : Fin r → Fin n → F, prob S {x | sumParam g A x ≠ 0} -
      𝔼 A : Fin r → Fin n → F, probU {x | sumParam g A x ≠ 0}| ≤ η := by
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans ?_
    calc 𝔼 A : Fin r → Fin n → F, |prob S {x | sumParam g A x ≠ 0} -
          probU {x | sumParam g A x ≠ 0}| ≤ 𝔼 _A : Fin r → Fin n → F, η :=
          expect_le_expect fun A _ => hS _ (hdeg A)
      _ = η := Fintype.expect_const η
  simp only [probU] at h3 ⊢
  have := abs_sub_le (prob S {x | g x ≠ 0})
    (𝔼 A : Fin r → Fin n → F, prob S {x | sumParam g A x ≠ 0}) (prob id {x | g x ≠ 0})
  have := abs_sub_le (𝔼 A : Fin r → Fin n → F, prob S {x | sumParam g A x ≠ 0})
    (𝔼 A : Fin r → Fin n → F, prob id {x | sumParam g A x ≠ 0}) (prob id {x | g x ≠ 0})
  rw [abs_sub_comm] at h2
  linarith

end Quant.Small
