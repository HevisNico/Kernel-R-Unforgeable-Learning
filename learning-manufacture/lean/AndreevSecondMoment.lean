module

public import AndreevNaturalPairs

/-! # The main term for the two-factor sum

At each first factor d, the logarithm of d and the first moment up to
the quotient add to approximately the logarithm of the full cutoff.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem double_main {L f : ℕ → K} {n : ℕ} {E : K} (ep : 0 ≤ E)
    (lp : 0 ≤ L n) (pos : ∀ i, 0 ≤ f i)
    (total : partialSum f n ≤ 15 * L n) (first : |partialSum f n - L n| ≤ E)
    (part : ∀ i ∈ Icc 1 n, |L i + partialSum f (n/i) - L n| ≤ E) :
    |doubleSum L f n - L n^2| ≤ 16 * E * L n := by
  have between : |doubleSum L f n - partialSum f n * L n| ≤ partialSum f n * E := by
    unfold doubleSum partialSum
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [← mul_sub, abs_mul, abs_of_nonneg (pos i)]
    exact mul_le_mul_of_nonneg_left (part i hi) (pos i)
  have tail : |partialSum f n * L n - L n^2| ≤ E * L n := by
    rw [sq, ← sub_mul, abs_mul, abs_of_nonneg lp]
    exact mul_le_mul_of_nonneg_right first lp
  obtain ⟨hl,hr⟩ := abs_le.mp (between.trans (mul_le_mul_of_nonneg_right total ep))
  obtain ⟨tl,tr⟩ := abs_le.mp tail
  rw [abs_le]
  constructor <;> linarith only [hl,hr,tl,tr]

theorem bound15 {L f : ℕ → K} {n : ℕ} (vanish : f 1 = 0)
    (lp : 0 ≤ L n) (high : 2 ≤ n → 1 ≤ 2 * L n)
    (est : partialSum f n ≤ L n + 7) :
    partialSum f n ≤ 15 * L n := by
  by_cases h : 2 ≤ n
  · linarith only [est,high h]
  · have eq : partialSum f n = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_Icc.mp hi
      rwa [show i = 1 by omega]
    rw [eq]
    exact mul_nonneg (by norm_num) lp

end Andreev.Tower
