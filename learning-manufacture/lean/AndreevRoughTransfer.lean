module

public import AndreevTowerPrimes

/-! # Transfer of a distribution error through a divisor sum

Only the inner sum needs uniform distribution. All dependence on the
signs of the outer weights disappears in a bound for their absolute
mass. The minimum in the estimate also handles very short segments.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k : ℕ}

def totalVariation (k X : ℕ) (u : ℕ → K) :=
  ∑ x : GroupAt k, ∑ d ∈ progression X x, |u d|

def transform (X : ℕ) (u : ℕ → K) (f : ℕ → GroupAt k → K) (a : GroupAt k) :=
  ∑ x : GroupAt k, ∑ d ∈ progression X x, u d * f (X/d) (a/x)

theorem transform_bound (X : ℕ) (u : ℕ → K) (f : ℕ → GroupAt k → K)
    (N B : K) (local_bound : ∀ i ≤ X, ∀ a b, |N * f i a - N * f i b| ≤ B)
    (a b : GroupAt k) :
    |N * transform X u f a - N * transform X u f b| ≤ totalVariation k X u * B := by
  unfold transform totalVariation
  rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  rw [mul_left_comm N, mul_left_comm N, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (local_bound _ (Nat.div_le_self _ _) _ _) (abs_nonneg _)

theorem mean_bound (g : GroupAt k → K) (B : K)
    (diff : ∀ a b, |(Fintype.card (GroupAt k) : K) * g a -
      (Fintype.card (GroupAt k) : K) * g b| ≤ B) (a : GroupAt k) :
    |(Fintype.card (GroupAt k) : K) * g a - ∑ b, g b| ≤ B := by
  have pos : 0 < (Fintype.card (GroupAt k) : K) := by exact_mod_cast Fintype.card_pos
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun b _ => diff a b)
  rw [sum_sub_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    ← mul_sum, ← mul_sub, abs_mul, abs_of_pos pos] at h
  exact (mul_le_mul_iff_right₀ pos).mp h

theorem transfer_size {C q l m : K} (hc : 0 ≤ C) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (mass : m * q ≤ C * (q+l)) :
    m * (C * q * min q l) ≤ 2 * C^2 * q * l := by
  have first := mul_le_mul_of_nonneg_left (min_le_right q l) hq
  have last := mul_le_mul_of_nonneg_left (min_le_left q l) hl
  have both : (q+l) * min q l ≤ 2 * q * l := by linarith only [first,last]
  have bd := mul_le_mul_of_nonneg_right mass (mul_nonneg hc (le_min hq hl))
  linarith only [bd, mul_le_mul_of_nonneg_left both (sq_nonneg C)]

end Andreev.Tower
