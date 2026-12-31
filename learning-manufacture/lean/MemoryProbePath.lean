import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Junction rates and path interpolation

Theorem 7 of *When can one network certify a memory law for all networks?*,
pp. 26–27. The inputs are the junction ratios and the expansion in the two
local contraction rules. No common retention rate is assumed.
-/

noncomputable section

namespace MemoryProbe.Path

open Finset

/-- Ratio of coincident to touching measurements, with p = c/d. -/
def ratio (p x : ℝ) : ℝ := (1 - p) / x + p / x^2

private theorem ratio_eq {x : ℝ} (hx : 0 < x) (p : ℝ) :
    ratio p x = x⁻¹ + p * (x⁻¹ * (x⁻¹ - 1)) := by
  unfold ratio
  field_simp
  ring

private theorem order_rate {p q x y : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (h : ratio p x = ratio q y) : x < y := by
  rw [ratio_eq hx, ratio_eq hy] at h
  by_contra! hle
  have lt : 1 < y⁻¹ := (one_lt_inv₀ hy).mpr hy'
  have cmp := (inv_le_inv₀ hx hy).mpr hle
  have c := mul_le_mul cmp (sub_le_sub_right cmp 1) (sub_nonneg.mpr ((one_lt_inv₀ hx).mpr hx').le)
    (inv_nonneg.mpr hy.le)
  have strict := mul_lt_mul_of_pos_right hpq (mul_pos (inv_pos.mpr hy) (sub_pos.mpr lt))
  linarith only [h, cmp, strict, mul_le_mul_of_nonneg_left c hp]

/-- The two measured ratios and the observed product at the intervening
edge determine the same p in any two explanations. -/
theorem parameter_unique {p q x y u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (h₁ : ratio p x = ratio q u) (h₂ : ratio p y = ratio q v)
    (he : x*y = u*v) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact ((mul_lt_mul_of_pos (order_rate hp h hx hx' hu hu' h₁)
      (order_rate hp h hy hy' hv hv' h₂) hx hv).ne he).elim
  · exact h
  exact ((mul_lt_mul_of_pos (order_rate hq h hu hu' hx hx' h₁.symm)
    (order_rate hq h hv hv' hy hy' h₂.symm) hu hy).ne he.symm).elim

theorem rate_unique {p x y : ℝ} (hp : 0 ≤ p)
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (h : ratio p x = ratio p y) : x = y := by
  rw [ratio_eq hx, ratio_eq hy] at h
  have a : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr hx'
  have b : 1 < y⁻¹ := (one_lt_inv₀ hy).mpr hy'
  have e : (x⁻¹ - y⁻¹) * (1 + p * (x⁻¹ + y⁻¹ - 1)) = 0 := by
    linarith
  have pos : 0 < 1 + p * (x⁻¹ + y⁻¹ - 1) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp (by linarith))
  exact inv_injective (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right pos.ne'))

/-- Consecutive interval choices are independent decisions. True means
that both edges use the same interval. -/
theorem realize (g : ℕ → Bool) : ∃ t : ℕ → Bool, ∀ i, (t i = t (i+1) ↔ g i = true) := by
  let t : ℕ → Bool := Nat.rec false fun i v => if g i then v else !v
  refine ⟨t, fun i => ?_⟩
  change t i = (if g i then t i else !t i) ↔ _
  cases g i <;> cases t i <;> decide

/-- False selects the touching interval (Q only), true selects the
identical interval. The second index records whether P or Q is used. -/
def rule (x : ℝ) (same independent : Bool) : ℝ :=
  if same then (if independent then (1-x) / x^2 else 1/x)
  else if independent then 0 else 1

def weight (x : ℝ) (same : Bool) : ℝ :=
  if same then x^2 / (1-x) else -x / (1-x)

private theorem local_sum {x : ℝ} (hx : 0 < x) (hx' : x < 1) (b : Bool) :
    (∑ g, rule x g b * weight x g) = if b then 1 else 0 := by
  have h := sub_pos.mpr hx'
  cases b <;> simp [rule, weight] <;> field_simp; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Multilinear contraction with one measurement rule at each junction. -/
def measurement (x : ι → ℝ) (F : (ι → Bool) → ℝ) (g : ι → Bool) : ℝ :=
  ∑ b : ι → Bool, F b * ∏ i, rule (x i) (g i) (b i)

/-- Equation (15) isolates the all-independent contraction by a finite
sum over all interval patterns. The length-one case has no junctions. -/
theorem interpolate (x : ι → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1)
    (F M : (ι → Bool) → ℝ) (hM : ∀ g, M g = measurement x F g) :
    1 + (∑ g : ι → Bool, M g * ∏ i, weight (x i) (g i)) = 1 + F (fun _ => true) := by
  simp only [hM, measurement, sum_mul, mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  have orth (b : ι → Bool) :
      (∑ g : ι → Bool, ∏ i, rule (x i) (g i) (b i) * weight (x i) (g i)) =
        if b = (fun _ => true) then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i a => rule (x i) a (b i) * weight (x i) a)]
    simp_rw [fun i => local_sum (hx i).1 (hx i).2 (b i)]
    split
    · next e => simp [e]
    next e =>
      obtain ⟨i, hi⟩ := Function.ne_iff.mp e
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp only [← mul_sum, orth, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

end MemoryProbe.Path
