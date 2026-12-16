module

public import AndreevRoughMertens

/-! # The loss from excluding small prime bases

Powers of a single prime contribute a geometric sum. Removing all
bases at most Y therefore costs at most twice the unrestricted
logarithmic moment through Y, independently of the final cutoff.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_apply_pow
  vonMangoldt_ne_zero_iff)

theorem power_representation {m : ℕ} (h : vonMangoldt m ≠ 0) :
    ∃ p ≤ m, ∃ d ≤ m, p.Prime ∧ 0 < d ∧ p^d = m :=
  (isPrimePow_nat_iff_bounded m).mp (vonMangoldt_ne_zero_iff.mp h)

theorem excluded_cover (Y n : ℕ) :
    partialSum unrestricted n - partialSum (retained Y) n ≤
      ∑ p ∈ (Icc 1 Y).filter Nat.Prime, ell p / (p:ℝ)^0 / (p-1) := by
  let w (m : ℕ) := unrestricted m - retained Y m
  have eq : partialSum w n = partialSum unrestricted n - partialSum (retained Y) n :=
    sum_sub_distrib _ _
  rw [← eq]
  apply power_cover ell w n 0
  · exact fun p hp => ⟨(mem_filter.mp hp).2.one_lt, log_nat p⟩
  intro m hm nz
  have bad : ¬m.Coprime Y.factorial := by
    intro co
    apply nz
    unfold w unrestricted retained coefficient
    rw [ite_eq_left co, sub_self]
  have val : w m = vonMangoldt m / m := by
    simp [w, unrestricted, retained, coefficient, bad]
  have ne : vonMangoldt m ≠ 0 := by
    intro e
    apply nz
    rw [val, e, zero_div]
  obtain ⟨p,_,d,dm,hp,dp,pow⟩ := power_representation ne
  have small : p ≤ Y := by
    by_contra! gt
    apply bad
    rw [← pow]
    exact (hp.coprime_factorial_of_lt gt).pow_left d
  have md := (mem_Icc.mp hm).2
  have ex : 0 + (d-1) + 1 = d := by omega
  refine ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,small⟩,hp⟩, d-1, by omega,
    by rw [ex,pow], ?_⟩
  rw [val, ex, ← pow, vonMangoldt_apply_pow dp.ne', vonMangoldt_apply_prime hp, Nat.cast_pow]
  rfl

theorem excluded_bound (Y n : ℕ) :
    partialSum unrestricted n - partialSum (retained Y) n ≤ 2 * (ell Y + 7) := by
  apply (excluded_cover Y n).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (unrestricted_bounds Y).2
    (by norm_num : (0:ℝ) ≤ 2))
  rw [partialSum, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime (Icc 1 Y))
    (fun p _ _ => mul_nonneg (by norm_num) (unrestricted_pos p)))
  apply sum_le_sum
  intro p hp
  have prime := (mem_filter.mp hp).2
  have large : (2:ℝ) ≤ p := by exact_mod_cast prime.two_le
  have pm : 0 < (p:ℝ)-1 := by linarith
  have pp : 0 < (p:ℝ) := by linarith
  rw [pow_zero, div_one, unrestricted, vonMangoldt_apply_prime prime, ell,
    ← mul_div_assoc, div_le_div_iff₀ pm pp]
  linarith only [mul_le_mul_of_nonneg_left large (log_nat p)]

theorem retained_lower (Y n : ℕ) :
    ell n - (2 * ell Y + 15) ≤ partialSum (retained Y) n := by
  linarith only [excluded_bound Y n, (unrestricted_bounds n).1]

theorem quotient_log {m n : ℕ} (hp : 0 < m) (le : m ≤ n) :
    ell n - 1 ≤ ell m + ell (n/m) ∧ ell m + ell (n/m) ≤ ell n := by
  have qp : 0 < n/m := Nat.div_pos le hp
  have low := Nat.mul_div_le n m
  have high : n ≤ 2 * (m * (n/m)) := by
    have e := Nat.lt_mul_div_succ n hp
    have t := Nat.le_mul_of_pos_right m qp
    rw [mul_add, mul_one] at e
    omega
  have add : ell (m * (n/m)) = ell m + ell (n/m) := by
    unfold ell
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr qp.ne')]
  rw [← add]
  refine ⟨?_, Moments.log_rise low⟩
  have top : ell n ≤ ell (2 * (m * (n/m))) := Moments.log_rise high
  have d : 0 < m * (n/m) := Nat.mul_pos hp qp
  unfold ell at top ⊢
  rw [Nat.cast_mul, Real.log_mul (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)
    (Nat.cast_ne_zero.mpr d.ne')] at top
  have h : Real.log ((2:ℕ) : ℝ) ≤ 1 := by
    push_cast
    linarith only [Real.log_two_lt_d9]
  exact sub_le_iff_le_add'.mpr (top.trans (add_le_add_left h _))

end Andreev.Tower
end
