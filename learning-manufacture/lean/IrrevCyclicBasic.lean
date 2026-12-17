import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite probability toolkit for the cyclic construction

Elementary finite information theory used for Section "Converting spatial dependence into a
time arrow" of the paper *Can every local observer miss the arrow of time?*
(`papers/local-arrow-of-time/arrow.tex`).

Conventions (shared with the other `Irrev` parts):
* a law on a finite type `α` is a function `p : α → ℝ` with `IsLaw p`, i.e. nonnegative weights
  summing to one;
* entropies and divergences are in bits, `ent p = -∑ p a * logb 2 (p a)` and
  `kl p r = ∑ p a * logb 2 (p a / r a)`;
* a joint law of a pair `(X, Y)` is a function `J : α × β → ℝ`; `joint ρ P` is the law of
  `(X, Y)` with `X ∼ ρ` and `Y ∣ X = x ∼ P x`; `rev J` is the time reversal `J^rev(x, y) = J(y, x)`
  and `asym J = KL(J ‖ J^rev)` is the total time asymmetry, i.e. `n σ` in (3).
-/

namespace Irrev
namespace Cyclic

open Finset Real

variable {α β ι A : Type*}

section Defs
variable [Fintype α] [Fintype β]

/-- A finite probability law: nonnegative real weights summing to one. -/
def IsLaw (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Shannon entropy in bits. -/
noncomputable def ent (p : α → ℝ) : ℝ := -∑ a, p a * logb 2 (p a)

/-- Kullback–Leibler divergence `KL(p ‖ r)` in bits. -/
noncomputable def kl (p r : α → ℝ) : ℝ := ∑ a, p a * logb 2 (p a / r a)

/-- The uniform law (written `λ` in the paper when `α = 𝔽₂^m`). -/
noncomputable def unif (α : Type*) [Fintype α] : α → ℝ := fun _ => ((Fintype.card α : ℝ))⁻¹

/-- First marginal of a joint law. -/
def fstLaw (J : α × β → ℝ) : α → ℝ := fun a => ∑ b, J (a, b)

/-- Second marginal of a joint law. -/
def sndLaw (J : α × β → ℝ) : β → ℝ := fun b => ∑ a, J (a, b)

/-- The law of `(X, Y)` with `X ∼ ρ` and `Y ∣ X = x ∼ P x`: `J(x, y) = ρ(x) P(y ∣ x)`. -/
def joint (ρ : α → ℝ) (P : α → β → ℝ) : α × β → ℝ := fun z => ρ z.1 * P z.1 z.2

/-- The time-reversed joint law `J^rev(x, y) = J(y, x)`. -/
def rev (J : α × α → ℝ) : α × α → ℝ := fun z => J z.swap

/-- Conditional entropy `H(Y ∣ X) = H(X, Y) - H(X)` in bits. -/
noncomputable def condEnt (J : α × β → ℝ) : ℝ := ent J - ent (fstLaw J)

/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)` in bits. -/
noncomputable def mutualInfo (J : α × β → ℝ) : ℝ := ent (fstLaw J) + ent (sndLaw J) - ent J

/-- Total time asymmetry `KL(J ‖ J^rev)` in bits; this is `n σ` in equation (3). -/
noncomputable def asym (J : α × α → ℝ) : ℝ := kl J (rev J)

/-- Push-forward of a law along a map. -/
def pushLaw [DecidableEq β] (μ : α → ℝ) (f : α → β) : β → ℝ :=
  fun b => ∑ a, if f a = b then μ a else 0

/-- Product law on `ι → A` with i.i.d. coordinates of law `b`. -/
def prodLaw [Fintype ι] (b : A → ℝ) : (ι → A) → ℝ := fun e => ∏ i, b (e i)

end Defs

/-- Binary entropy `H₂(p)` in bits. -/
noncomputable def binEnt (p : ℝ) : ℝ := -(p * logb 2 p) - (1 - p) * logb 2 (1 - p)

/-! ### Elementary identities -/

lemma mul_logb_mul (x y : ℝ) :
    x * y * logb 2 (x * y) = y * (x * logb 2 x) + x * (y * logb 2 y) := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  rcases eq_or_ne y 0 with hy | hy
  · simp [hy]
  rw [logb_mul hx hy]; ring

section Fin
variable [Fintype α] [Fintype β]

lemma isLaw_unif [Nonempty α] : IsLaw (unif α) := by
  refine ⟨fun _ => by simp [unif], ?_⟩
  simp [unif, Finset.card_univ]

lemma unif_pos [Nonempty α] (a : α) : 0 < unif α a := by
  simp [unif, Fintype.card_pos]

lemma ent_unif [Nonempty α] : ent (unif α) = logb 2 (Fintype.card α) := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [ent, unif, Finset.card_univ, logb_inv]

/-- `KL(p ‖ r) ≥ 0` (Gibbs' inequality) for a law `p` and a strictly positive law `r`. -/
lemma kl_nonneg {p r : α → ℝ} (hp : IsLaw p) (hr : IsLaw r) (hrpos : ∀ a, 0 < r a) :
    0 ≤ kl p r := by
  have key : ∀ a, p a - r a ≤ p a * log (p a / r a) := by
    intro a
    rcases (hp.1 a).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [(hrpos a).le]
    · have h1 : log (r a / p a) ≤ r a / p a - 1 := log_le_sub_one_of_pos (div_pos (hrpos a) hpos)
      have h2 : log (p a / r a) = -log (r a / p a) := by
        rw [← log_inv, inv_div]
      rw [h2]
      have : p a * (r a / p a - 1) = r a - p a := by field_simp
      nlinarith [hpos]
  have hsum : 0 ≤ ∑ a, p a * log (p a / r a) := by
    have := Finset.sum_le_sum (fun a (_ : a ∈ (univ : Finset α)) => key a)
    rw [Finset.sum_sub_distrib, hp.2, hr.2, sub_self] at this
    exact this
  have : kl p r = (∑ a, p a * log (p a / r a)) / log 2 := by
    simp only [kl, logb, Finset.sum_div, mul_div_assoc]
  rw [this]
  exact div_nonneg hsum (log_nonneg one_le_two)

/-- `KL(p ‖ λ) = log₂ |α| - H(p)` for a law `p` and the uniform law `λ`. -/
lemma kl_unif [Nonempty α] {p : α → ℝ} (hp : IsLaw p) :
    kl p (unif α) = logb 2 (Fintype.card α) - ent p := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have term : ∀ a, p a * logb 2 (p a / unif α a)
      = p a * logb 2 (Fintype.card α) + p a * logb 2 (p a) := by
    intro a
    rcases eq_or_ne (p a) 0 with h | h
    · simp [h]
    · rw [unif, div_inv_eq_mul, logb_mul h hc]; ring
  simp only [kl, term, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, ent]
  ring

/-- For strictly positive laws, `KL(p ‖ r) = E_p log p - E_p log r`. -/
lemma kl_eq_sub {p r : α → ℝ} (hp : ∀ a, 0 < p a) (hr : ∀ a, 0 < r a) :
    kl p r = ∑ a, p a * logb 2 (p a) - ∑ a, p a * logb 2 (r a) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [logb_div (hp a).ne' (hr a).ne']; ring

omit [Fintype α] in
lemma fstLaw_joint {ρ : α → ℝ} {P : α → β → ℝ} (hP : ∀ a, ∑ b, P a b = 1) :
    fstLaw (joint ρ P) = ρ := by
  funext a
  simp [fstLaw, joint, ← Finset.mul_sum, hP a]

/-- Chain rule: `H(X, Y) = H(X) + ∑ₓ ρ(x) H(P(· ∣ x))` when every row of `P` sums to one. -/
lemma ent_joint {ρ : α → ℝ} {P : α → β → ℝ} (hP : ∀ a, ∑ b, P a b = 1) :
    ent (joint ρ P) = ent ρ + ∑ a, ρ a * ent (P a) := by
  simp only [ent, joint, Fintype.sum_prod_type, mul_logb_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, hP, one_mul, Finset.mul_sum, mul_neg]
  simp only [Finset.sum_neg_distrib]
  ring

lemma condEnt_joint {ρ : α → ℝ} {P : α → β → ℝ} (hP : ∀ a, ∑ b, P a b = 1) :
    condEnt (joint ρ P) = ∑ a, ρ a * ent (P a) := by
  rw [condEnt, ent_joint hP, fstLaw_joint hP]; ring

/-! ### Push-forward -/

/-- The entropy of a push-forward is at most the entropy of the original law. -/
lemma ent_pushLaw_le [DecidableEq β] {μ : α → ℝ} (hμ : ∀ a, 0 ≤ μ a) (f : α → β) :
    ent (pushLaw μ f) ≤ ent μ := by
  have hrw : ∑ b, pushLaw μ f b * logb 2 (pushLaw μ f b)
      = ∑ a, μ a * logb 2 (pushLaw μ f (f a)) := by
    simp only [pushLaw, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]; simp
  have hle : ∀ a, μ a ≤ pushLaw μ f (f a) := by
    intro a
    have := Finset.single_le_sum (f := fun a' => if f a' = f a then μ a' else 0)
      (fun a' _ => by split_ifs <;> simp [hμ a']) (Finset.mem_univ a)
    simpa [pushLaw] using this
  simp only [ent, hrw, neg_le_neg_iff]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases (hμ a).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two hpos (hle a)) hpos.le

lemma isLaw_pushLaw [DecidableEq β] {μ : α → ℝ} (hμ : IsLaw μ) (f : α → β) :
    IsLaw (pushLaw μ f) := by
  refine ⟨fun b => Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hμ.1 a], ?_⟩
  simp only [pushLaw]
  rw [Finset.sum_comm]
  simp [hμ.2]

end Fin

/-! ### Product laws -/

section Prod
variable [Fintype ι] [DecidableEq ι] [Fintype A]

/-- Sums against a product law factor: `∑ₑ ∏ᵢ b(eᵢ) ∏ᵢ w(eᵢ) = (∑ₐ b(a) w(a))^|ι|`
(the binomial theorem in the case `A = 𝔽₂`). -/
lemma sum_prodLaw_mul_prod (b w : A → ℝ) :
    ∑ e : ι → A, prodLaw b e * ∏ i, w (e i) = (∑ a, b a * w a) ^ Fintype.card ι := by
  have := (Fintype.prod_sum (fun (_ : ι) (a : A) => b a * w a)).symm
  simp only [Finset.prod_const, Finset.card_univ] at this
  rw [← this]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [prodLaw, Finset.prod_mul_distrib]

lemma sum_prodLaw (b : A → ℝ) :
    ∑ e : ι → A, prodLaw b e = (∑ a, b a) ^ Fintype.card ι := by
  simpa using sum_prodLaw_mul_prod (ι := ι) b (fun _ => 1)

lemma isLaw_prodLaw {b : A → ℝ} (hb : IsLaw b) : IsLaw (prodLaw (ι := ι) b) :=
  ⟨fun e => Finset.prod_nonneg fun i _ => hb.1 (e i), by rw [sum_prodLaw, hb.2, one_pow]⟩

omit [DecidableEq ι] [Fintype A] in
lemma prodLaw_pos {b : A → ℝ} (hb : ∀ a, 0 < b a) (e : ι → A) : 0 < prodLaw b e :=
  Finset.prod_pos fun i _ => hb (e i)

/-- Expectation of a function of one coordinate under a product law. -/
lemma sum_prodLaw_mul_apply {b : A → ℝ} (hb : ∑ a, b a = 1) (j : ι)
    (g : A → ℝ) : ∑ e : ι → A, prodLaw b e * g (e j) = ∑ a, b a * g a := by
  have h := (Fintype.prod_sum (fun (i : ι) (a : A) => if i = j then b a * g a else b a)).symm
  have lhs : ∏ i, ∑ a, (if i = j then b a * g a else b a) = ∑ a, b a * g a := by
    have : ∀ i, (∑ a, (if i = j then b a * g a else b a))
        = if i = j then ∑ a, b a * g a else 1 := by
      intro i; split_ifs <;> simp [hb]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_ite_eq']
    simp
  rw [lhs] at h
  rw [← h]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : ∀ i, (if i = j then b (e i) * g (e i) else b (e i))
      = b (e i) * (if i = j then g (e i) else 1) := by
    intro i; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp [prodLaw]

/-- The entropy of an i.i.d. product law is additive: `H(b^{⊗ι}) = |ι| H(b)`. -/
lemma ent_prodLaw {b : A → ℝ} (hb : IsLaw b) (hbpos : ∀ a, 0 < b a) :
    ent (prodLaw (ι := ι) b) = Fintype.card ι * ent b := by
  have hlog : ∀ e : ι → A, logb 2 (prodLaw b e) = ∑ i, logb 2 (b (e i)) :=
    fun e => logb_prod _ _ fun i _ => (hbpos (e i)).ne'
  have hm : ∀ j : ι, ∑ e : ι → A, prodLaw b e * logb 2 (b (e j)) = ∑ a, b a * logb 2 (b a) :=
    fun j => sum_prodLaw_mul_apply hb.2 j (fun a => logb 2 (b a))
  simp only [ent, hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Prod

end Cyclic
end Irrev
