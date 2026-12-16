module

public import AndreevSieveWeights

/-! # Mean mass below the splitting point

The auxiliary harmonic sum ranges from u to vy. Subtracting the
initial segment before estimating the sum removes the modulus from
the bound. The threshold y is either small or comparable on a log
scale to the current threshold z.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower.Sieve
open Finset

variable {k y z u v : ℕ}

theorem harmonic_interval (le : u ≤ v) :
    ∑ i ∈ Ioc u v, (i:ℝ)⁻¹ ≤ 1 + ell v - ell u := by
  have eq : initial ℝ v = initial ℝ u + ∑ i ∈ Ioc u v, (i:ℝ)⁻¹ := by
    have same (n : ℕ) : Icc 1 n = Ioc 0 n := by ext i; rw [mem_Icc,mem_Ioc]; rfl
    unfold initial
    rw [same,same,split_sum _ (Nat.zero_le u) le]
  rw [initial_real, initial_real] at eq
  have low : ell u ≤ (_root_.harmonic u : ℝ) :=
    (ell_inc (Nat.le_succ u)).trans (log_add_one_le_harmonic _)
  have high : (_root_.harmonic v : ℝ) ≤ 1 + ell v := harmonic_le_one_add_log v
  linarith only [low,high,eq]

theorem initial_lower (hy : 1 ≤ y) : 1 ≤ initial ℝ y ∧ ell y ≤ initial ℝ y := by
  constructor
  · have one : (1:ℕ) ∈ Icc 1 y := mem_Icc.mpr ⟨le_rfl,hy⟩
    have low := single_le_sum (f := fun m : ℕ => (m:ℝ)⁻¹)
      (fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m)) one
    simpa only [initial,Nat.cast_one,inv_one] using low
  · rw [initial_real]
    exact (ell_inc (Nat.le_succ y)).trans (log_add_one_le_harmonic _)

theorem sparse_cap (lo : step k ≤ u) (hi : u ≤ v) (lim : v ≤ cut k z)
    (hy : 1 ≤ y) (le : y ≤ z) (scale : ell z < 1000 ∨ 88 * ell z ≤ 100 * ell y) :
    ∑ m ∈ sparse y u v, (m:ℝ)⁻¹ ≤ 200000 := by
  have vp := (Nat.zero_lt_of_lt (step_large k)).trans_le (lo.trans hi)
  have eq : ell (v*y) = ell v + ell y := by
    unfold ell
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr vp.ne')
      (Nat.cast_ne_zero.mpr (show 0 < y from hy).ne')]
  have top := (height_mono k lim)
  rw [cut_height k (hy.trans le)] at top
  unfold height at top
  have bot : logStep k ≤ ell u := ell_inc lo
  have bd := (sparse_product (K := ℝ) u v y).trans
    (harmonic_interval (hi.trans (Nat.le_mul_of_pos_right _ hy)))
  obtain ⟨one,large⟩ := initial_lower hy
  apply (mul_le_mul_iff_left₀ (lt_of_lt_of_le zero_lt_one one)).mp
  rcases scale with small | big
  · linarith only [bd,eq,bot,top,ell_inc le,small,one]
  · linarith only [bd,eq,bot,top,ell_inc le,big,one,large]

def allowance (z : ℕ) : ℝ := 200000 * 128^32 * (1 + ell z)^32

theorem short_sum (lo : step k ≤ u) (hi : u ≤ v) (lim : v ≤ cut k z)
    (hy : 1 ≤ y) (le : y ≤ z) (scale : ell z < 1000 ∨ 88 * ell z ≤ 100 * ell y) :
    ∑ m ∈ sparse y u v, weight k m ≤ allowance z := by
  have h : 0 ≤ 128 * (1 + ell z) :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (ell_pos z))
  calc
    _ ≤ ∑ m ∈ sparse y u v, (m:ℝ)⁻¹ * (128 * (1 + ell z))^32 := by
      apply sum_le_sum
      intro m hm
      obtain ⟨left,right⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      have top := height_mono k (right.trans lim)
      rw [cut_height k (hy.trans le)] at top
      rw [weight,div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos (lo.trans left.le))
        (by linarith only [top]) _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ 200000 * (128 * (1 + ell z))^32 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sparse_cap lo hi lim hy le scale) (pow_nonneg h _)
    _ = _ := by rw [allowance, mul_pow, mul_assoc]

end Andreev.Tower.Sieve
end
