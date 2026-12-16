module

public import AndreevSieveIntervals
public import AndreevRoughDistribution

/-! # Choosing the smaller sieve threshold

For large z choose y with log y between 88 and 89 percent of log z.
The harmonic prime estimate bounds the total reciprocal mass removed
at this step. For smaller z the recursion removes just one integer.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower.Sieve
open Finset

theorem prime_mass (n : ℕ) :
    ell n - 3 ≤ partialSum (onPrimes 1) n ∧ partialSum (onPrimes 1) n ≤ ell n + 7 := by
  have eq : retained 1 = unrestricted := by
    funext m
    simp [retained, coefficient, unrestricted]
  have low := proper_cover (Y := 1) (by decide) n
  rw [eq, show ell 1 = 0 by simp [ell], Nat.cast_one, div_one] at low
  have high : partialSum (onPrimes 1) n ≤ partialSum (retained 1) n :=
    sum_le_sum fun m _ => (onPrimes_bounds 1 m).2
  exact ⟨by linarith only [low, (unrestricted_bounds n).1],high.trans (retained_upper 1 n)⟩

theorem reciprocal_pos (y z : ℕ) : 0 ≤ reciprocal ℝ y z := by
  unfold reciprocal
  apply sum_nonneg
  intro p _
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg p)
  · exact le_rfl

theorem reciprocal_step (y : ℕ) : reciprocal ℝ y (y+1) ≤ 1 := by
  rw [reciprocal, sum_Ioc_succ_top le_rfl]
  simp only [Ioc_self, sum_empty, zero_add]
  split
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ y+1 by omega))
  · exact zero_le_one

variable {y z : ℕ}

theorem reciprocal_large (le : y ≤ z) (big : 1000 ≤ ell z)
    (lo : 88 * ell z ≤ 100 * ell y) : reciprocal ℝ y z ≤ 1/4 := by
  have bd : ell y * reciprocal ℝ y z ≤ ∑ p ∈ Ioc y z, onPrimes 1 p := by
    rw [reciprocal, mul_sum]
    apply sum_le_sum
    intro p hp
    split
    next prime =>
      rw [onPrimes, coefficient, primePart, ite_eq_left prime,
        ite_eq_left (show p.Coprime (Nat.factorial 1) by simp), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (ell_inc (mem_Ioc.mp hp).1.le)
        (inv_nonneg.mpr (Nat.cast_nonneg p))
    next bad => rw [onPrimes_zero 1 p bad, mul_zero]
  have eq : partialSum (onPrimes 1) z = partialSum (onPrimes 1) y +
      ∑ p ∈ Ioc y z, onPrimes 1 p := by
    have same (n : ℕ) : Icc 1 n = Ioc 0 n := by ext i; rw [mem_Icc,mem_Ioc]; rfl
    unfold partialSum
    rw [same,same,split_sum _ (Nat.zero_le y) le]
  have pos : 0 < ell y := by linarith only [big,lo]
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [big,lo,bd,eq,(prime_mass z).2,(prime_mass y).1]

theorem smaller (big : 1000 ≤ ell z) :
    ∃ y : ℕ, 1 ≤ y ∧ y < z ∧ 88 * ell z ≤ 100 * ell y ∧ 100 * ell y ≤ 89 * ell z := by
  classical
  let P (n : ℕ) := 88 * ell z ≤ 100 * ell n
  have ex : ∃ n, P n := ⟨z,by unfold P; linarith only [big]⟩
  let m := Nat.find ex
  have lo : 88 * ell z ≤ 100 * ell m := Nat.find_spec ex
  have pos : 1 ≤ m := by
    by_contra! h
    have e : m = 0 := by omega
    rw [e,show ell 0 = 0 by simp [ell]] at lo
    linarith only [lo,big]
  have prev : ¬P (m-1) := Nat.find_min ex (show m-1 < m by omega)
  have inc : ell m - ell (m-1) ≤ 1 := by
    have h := Moments.log_step (m-1)
    rw [Nat.sub_add_cancel pos] at h
    exact h
  unfold P at prev
  have hi : 100 * ell m ≤ 89 * ell z := by linarith only [prev,inc,big]
  refine ⟨m,pos,?_,lo,hi⟩
  by_contra! le
  linarith only [ell_inc le,hi,big]

end Andreev.Tower.Sieve
end
