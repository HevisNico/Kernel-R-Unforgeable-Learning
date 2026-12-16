module

public import AndreevPrimePowerTail

/-! # A telescoping bound for powers of large bases

The contribution of exponents two and above at base p is bounded by
log(p) / (p (p-1)). The successive differences of (log(x)+2)/x
majorize these terms, using only the bound on the log increments.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem tail_step {x u v : K} (large : 1 ≤ x) (inc : x * (v-u) ≤ 1) :
    v / (x+1) / x ≤ (u+2) / x - (v+2) / (x+1) := by
  have pos := zero_lt_one.trans_le large
  have diff : v-u ≤ 1 := by
    by_cases h : 0 ≤ v-u
    · exact (le_mul_of_one_le_left h large).trans inc
    · exact (le_of_not_ge h).trans zero_le_one
  have xp := add_pos pos zero_lt_one
  field_simp
  linarith only [inc,diff]

theorem sum_tail (L : ℕ → K) (pos : ∀ i, 0 ≤ L i)
    (step : ∀ i : ℕ, 0 < i → (i:K) * (L (i+1) - L i) ≤ 1)
    {Y : ℕ} (hy : 0 < Y) (n : ℕ) :
    ∑ p ∈ Ioc Y n, L p / (p:K)^1 / (p-1) ≤ (L Y + 2) / Y := by
  let F (i : ℕ) := (L i + 2) / i
  have fp (i : ℕ) : 0 ≤ F i :=
    div_nonneg (add_nonneg (pos i) (by norm_num)) (Nat.cast_nonneg _)
  by_cases le : Y ≤ n
  · have eq : Ioc Y n = Ico (Y+1) (n+1) := by
      ext i
      rw [mem_Ioc, mem_Ico]
      omega
    rw [eq, ← sum_Ico_add' _ Y n 1]
    have aux (i : ℕ) (hi : i ∈ Ico Y n) :
        L (i+1) / ((i+1 : ℕ) : K)^1 / (((i+1 : ℕ) : K)-1) ≤ -F (i+1) - -F i := by
      have h := hy.trans_le (mem_Ico.mp hi).1
      unfold F
      rw [pow_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        sub_neg_eq_add, add_comm (-_), ← sub_eq_add_neg]
      exact tail_step (by exact_mod_cast (show 1 ≤ i from h)) (step i h)
    apply (sum_le_sum aux).trans
    rw [sum_Ico_sub (fun i => -F i) le]
    change -F n - -F Y ≤ F Y
    linarith only [fp n]
  · rw [Ioc_eq_empty_of_le (le_of_not_ge le), sum_empty]
    exact fp Y

end Andreev.Tower
