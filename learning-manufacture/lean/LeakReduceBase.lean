import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform probability on finite sets for the adaptive reduction

Shared tools for the formalisation of the reduction in "One-bit leakage from shifted tables and
adaptive derandomization" (consensus.tex, §§15–22). Every probability in the reduction is the
uniform law on a finite set of seeds: `pr p = 𝔼 a, ind (p a)`.

Main results
* `pr_abs_ge`: if `|f| ≤ 1` and `|𝔼 f| ≥ 2ε` then `|f| ≥ ε` with probability at least `ε`
  (used for the suffixes in §16 and the good points in §17).
* `markov`, `pr_or_le`, `pr_not`, `pr_mono`.
* `expect_prod`: expectation over a product is an iterated expectation.
* `expect_update`: resampling one coordinate of a uniform function keeps it uniform.
-/

namespace Leak.Reduce
open Finset
open scoped BigOperators

noncomputable section

open Classical in
/-- The indicator of a proposition, as a real number. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]

theorem ind_neg {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases h : p
  · rw [ind_pos h]; norm_num
  · rw [ind_neg h]

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_pos h]
  · rw [ind_neg h]; norm_num

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg q

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by
  by_cases hp : p <;> simp [ind, hp]

theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by
  rw [show p = q from propext h]

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Probability of an event under the uniform law on a finite type. -/
def pr (p : α → Prop) : ℝ := 𝔼 a, ind (p a)

theorem pr_nonneg (p : α → Prop) : 0 ≤ pr p :=
  Finset.expect_nonneg fun a _ => ind_nonneg (p a)

theorem pr_le_one [Nonempty α] (p : α → Prop) : pr p ≤ 1 := by
  unfold pr
  calc (𝔼 a, ind (p a)) ≤ 𝔼 _a : α, (1 : ℝ) :=
        Finset.expect_le_expect fun a _ => ind_le_one (p a)
    _ = 1 := Fintype.expect_const 1

theorem pr_mono {p q : α → Prop} (h : ∀ a, p a → q a) : pr p ≤ pr q :=
  Finset.expect_le_expect fun a _ => ind_mono (h a)

theorem pr_congr {p q : α → Prop} (h : ∀ a, p a ↔ q a) : pr p = pr q := by
  unfold pr; congr 1; funext a; exact ind_congr (h a)

theorem pr_or_le (p q : α → Prop) : pr (fun a => p a ∨ q a) ≤ pr p + pr q := by
  unfold pr
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun a _ => ind_or_le (p a) (q a)

theorem pr_not [Nonempty α] (p : α → Prop) : pr (fun a => ¬p a) = 1 - pr p := by
  unfold pr
  simp_rw [ind_not]
  rw [Finset.expect_sub_distrib, Fintype.expect_const]

theorem pr_false : pr (fun _ : α => False) = 0 := by
  simp [pr, ind]

theorem pr_true [Nonempty α] : pr (fun _ : α => True) = 1 := by
  simp [pr, ind]

/-- **Markov's inequality.** -/
theorem markov (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (c : ℝ) :
    c * pr (fun a => c ≤ f a) ≤ 𝔼 a, f a := by
  unfold pr
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases h : c ≤ f a
  · rw [ind_pos h, mul_one]; exact h
  · rw [ind_neg h, mul_zero]; exact hf a

/-- Markov's inequality, divided form. -/
theorem markov' (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) {c : ℝ} (hc : 0 < c) :
    pr (fun a => c ≤ f a) ≤ (𝔼 a, f a) / c := by
  rw [le_div_iff₀ hc, mul_comm]; exact markov f hf c

/-- **A large mean forces a large fraction.** If `|f| ≤ 1` and `|𝔼 f| ≥ 2ε`, then `|f| ≥ ε`
on at least an `ε` fraction. -/
theorem pr_abs_ge (f : α → ℝ) (hf : ∀ a, |f a| ≤ 1) {ε : ℝ} (h : 2 * ε ≤ |𝔼 a, f a|) :
    ε ≤ pr (fun a => ε ≤ |f a|) := by
  rcases lt_or_ge ε 0 with hε | hε
  · exact hε.le.trans (pr_nonneg _)
  have hp : ∀ a, |f a| ≤ ind (ε ≤ |f a|) + ε := by
    intro a
    by_cases hb : ε ≤ |f a|
    · rw [ind_pos hb]; linarith [hf a]
    · rw [ind_neg hb]; linarith
  have h1 : |𝔼 a, f a| ≤ 𝔼 a, |f a| := Finset.abs_expect_le _ _
  have h2 : (𝔼 a, |f a|) ≤ 𝔼 a, (ind (ε ≤ |f a|) + ε) :=
    Finset.expect_le_expect fun a _ => hp a
  have h3 : (𝔼 a, (ind (ε ≤ |f a|) + ε)) = pr (fun a => ε ≤ |f a|) + ε := by
    rcases isEmpty_or_nonempty α with hα | hα
    · have : (2 : ℝ) * ε ≤ 0 := by simpa using h
      unfold pr; simp only [Finset.univ_eq_empty, Finset.expect_empty]; linarith
    · rw [Finset.expect_add_distrib, Fintype.expect_const]; rfl
  linarith

/-- Expectation over a product of finite types. -/
theorem expect_prod (f : α × β → ℝ) : 𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- Probability of a product event. -/
theorem pr_prod (p : α → Prop) (q : β → Prop) :
    pr (fun x : α × β => p x.1 ∧ q x.2) = pr p * pr q := by
  unfold pr
  rw [expect_prod]
  simp_rw [ind_and, ← Finset.mul_expect, ← Finset.expect_mul]

/-- **Resampling one coordinate.** For a uniform `Z : ι → γ`, replacing the coordinate `j` by an
independent uniform value gives again a uniform function. -/
theorem expect_update {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [Nonempty γ]
    (j : ι) (H : (ι → γ) → ℝ) :
    𝔼 Z, 𝔼 z, H (Function.update Z j z) = 𝔼 Z, H Z := by
  let e := Equiv.piSplitAt j (fun _ : ι => γ)
  have hupd : ∀ (a z : γ) (R : {i // i ≠ j} → γ),
      Function.update (e.symm (a, R)) j z = e.symm (z, R) := by
    intro a z R
    funext i
    by_cases hi : i = j
    · subst hi; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, Function.update, hi]
  have h1 : (𝔼 Z, 𝔼 z, H (Function.update Z j z)) =
      𝔼 p : γ × ({i // i ≠ j} → γ), 𝔼 z, H (Function.update (e.symm p) j z) :=
    Fintype.expect_equiv e _ _ (fun Z => by simp)
  have h2 : (𝔼 Z, H Z) = 𝔼 p : γ × ({i // i ≠ j} → γ), H (e.symm p) :=
    Fintype.expect_equiv e _ _ (fun Z => by simp)
  rw [h1, h2, expect_prod, expect_prod]
  simp_rw [hupd]
  rw [Fintype.expect_const]
  exact Finset.expect_comm _ _ _

/-- Independence of one coordinate of a uniform function: if `F` does not read the coordinate
`j`, then `𝔼 F(Z) G(Z j) = 𝔼 F · 𝔼 G`. -/
theorem expect_mul_coord {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [Nonempty γ]
    (j : ι) (F : (ι → γ) → ℝ) (G : γ → ℝ)
    (hF : ∀ Z z, F (Function.update Z j z) = F Z) :
    𝔼 Z, F Z * G (Z j) = (𝔼 Z, F Z) * 𝔼 z, G z := by
  rw [← expect_update j (fun Z => F Z * G (Z j))]
  simp_rw [hF, Function.update_self, ← Finset.mul_expect, ← Finset.expect_mul]

end

end Leak.Reduce
