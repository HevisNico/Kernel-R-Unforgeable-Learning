module

public import ExposureCosh

/-! The weighted symbol count lemma for any binary vector alphabet, with
Boolean weights and arbitrary positive integer moment order. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {J V X : Type} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module F V]
  [Fintype V] [Fintype X] [Nonempty X] {t : ℕ} {a : ℝ}

def weighted (b : J → Bool) (y : V) (z : J → V) :=
  ∑ j, symbol y (b j) (z j)

def mean (M Q : ℕ) := (M:ℝ) * (Q:ℝ)⁻¹

theorem weighted_moment {T : X → J → V} (h : Sparse T (2*t) a) (ha : 0 ≤ a)
    (ht : 0 < t) (hm : (t:ℝ) ≤ mean (Fintype.card J) (Fintype.card V))
    (b : J → Bool) (y : V) :
    (𝔼 x, weighted b y (T x) ^ (2*t)) ≤
      (4 * Real.exp 1 * t * mean (Fintype.card J) (Fintype.card V))^t +
      (Fintype.card J:ℝ)^(2*t)*a := by
  let u := fun j (z : J → V) => symbol y (b j) (z j)
  have he := moment_compare (n := 2*t) u (fun j => symbol_mixture y (b j) j)
    (T := T) (by rwa [mul_one]) ha
  have hi := (symbol_centered y).moment b ht hm
  refine he.trans (add_le_add_left ?_ _)
  convert hi using 2
  · congr 1; exact Subsingleton.elim _ _
  · rfl

theorem moment_budget {μ : ℝ} (ht : 0 < t) (hm : 0 ≤ μ) :
    (4 * Real.exp 1 * t * μ)^t + μ^t ≤ (12*t*μ)^t := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : 4 * Real.exp 1 * t * μ ≤ 11 * t * μ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_one_lt_d9]) (by positivity)) hm
  have h₂ : μ ≤ 1*t*μ := le_mul_of_one_le_left hm (by simpa using ht')
  refine le_trans (add_le_add (pow_le_pow_left₀ (by positivity) h₁ t)
    (pow_le_pow_left₀ hm h₂ t)) ?_
  have h := pow_add_pow_le (show 0 ≤ 11 * (t:ℝ) * μ by positivity)
    (show 0 ≤ 1 * (t:ℝ) * μ by positivity) ht.ne'
  rwa [show 11*(t:ℝ)*μ+1*t*μ = 12*t*μ by ring] at h

theorem scaled_moment {T : X → J → V} (h : Sparse T (2*t) a) (ha : 0 ≤ a)
    (ht : 0 < t) (hm : (t:ℝ) ≤ mean (Fintype.card J) (Fintype.card V))
    (he : (Fintype.card J:ℝ)^(2*t)*a ≤ mean (Fintype.card J) (Fintype.card V)^t)
    (b : J → Bool) (y : V) :
    (𝔼 x, weighted b y (T x) ^ (2*t)) ≤
      (12*t*mean (Fintype.card J) (Fintype.card V))^t := by
  exact (weighted_moment h ha ht hm b y).trans
    ((add_le_add_right he _).trans (moment_budget ht ((Nat.cast_nonneg _).trans hm)))

end Exposure
