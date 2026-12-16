module

public import AndreevSieveStart
public import AndreevSieveShort

/-! # A uniform discrepancy estimate by strong induction

Up to a fixed Z, the factor 8^z pays for descending one step.
Beyond Z that factor is constant. The shorter logarithmic scale
pays for the two appearances of the previous discrepancy, and
the reciprocal prime sum pays for all the removed factors together.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower.Sieve
open Finset

def budget (Z z : ℕ) : ℝ := constant * 8 ^ (min z Z) * (1 + ell z)^32

variable {Z y z : ℕ}

theorem cutoff_exists : ∃ Z : ℕ, 1000 ≤ ell Z := by
  refine ⟨2^2000,?_⟩
  rw [ell, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  linarith only [Real.log_two_gt_d9]

theorem constant_pos : 0 ≤ constant := by norm_num [constant]

theorem budget_low (Z z : ℕ) : constant ≤ budget Z z := by
  have one : 1 ≤ 1 + ell z := le_add_of_nonneg_right (ell_pos z)
  have bd := le_mul_of_one_le_right constant_pos
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n := min z Z))
  exact bd.trans (le_mul_of_one_le_right (constant_pos.trans bd) (one_le_pow₀ one))

theorem budget_pos (Z z : ℕ) : 0 ≤ budget Z z := constant_pos.trans (budget_low Z z)

theorem budget_mono (Z : ℕ) : Monotone (budget Z) := by
  intro i j le
  have low := add_nonneg zero_le_one (ell_pos i)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (min_le_min_right Z le)) constant_pos
  · exact pow_le_pow_left₀ low (add_le_add_right (ell_inc le) _) _
  · exact pow_nonneg low _
  · exact mul_nonneg constant_pos (by positivity)

theorem allowance_le (Z z : ℕ) : 4 * allowance z ≤ budget Z z := by
  rw [allowance,← mul_assoc,budget]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (add_nonneg zero_le_one (ell_pos z)) _)
  exact (show 4*(200000*128^32) ≤ constant by norm_num [constant]).trans
    (le_mul_of_one_le_right constant_pos (one_le_pow₀ (by norm_num)))

theorem budget_step (hz : 1 ≤ z) (le : z ≤ Z) :
    8 * budget Z (z-1) ≤ budget Z z := by
  have less : z-1 ≤ z := Nat.sub_le _ _
  have lt := add_nonneg zero_le_one (ell_pos (z-1))
  have pow := pow_le_pow_left₀ lt (add_le_add_right (ell_inc less) _) 32
  rw [budget,budget,min_eq_left le,min_eq_left (less.trans le)]
  have split : (8:ℝ)^z = 8^(z-1) * 8 := by
    rw [← pow_succ,Nat.sub_add_cancel hz]
  rw [split,← mul_assoc,← mul_assoc constant,mul_comm (8:ℝ) (constant * _)]
  exact mul_le_mul_of_nonneg_left pow (mul_nonneg (mul_nonneg constant_pos (by positivity))
    (by norm_num))

theorem budget_jump (le : y ≤ z) (big : 1000 ≤ ell z) (hi : 100 * ell y ≤ 89 * ell z) :
    8 * budget Z y ≤ budget Z z := by
  have low := add_nonneg zero_le_one (ell_pos y)
  have small : 1 + ell y ≤ 9/10 * (1 + ell z) := by linarith only [hi,big]
  have bd : 8 * (1 + ell y)^32 ≤ (1 + ell z)^32 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low small 32)
      (by norm_num : (0:ℝ) ≤ 8)).trans
    rw [mul_pow,← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg (add_nonneg zero_le_one (ell_pos z)) _)
      (by norm_num)
  rw [budget,budget,mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (min_le_min_right _ le)) constant_pos) bd
    (mul_nonneg (by norm_num) (pow_nonneg low _)) (mul_nonneg constant_pos (by positivity))

theorem descend (far : 1000 ≤ ell Z) (hz : 1 < z) :
    ∃ y : ℕ, 1 ≤ y ∧ y < z ∧ (ell z < 1000 ∨ 88 * ell z ≤ 100 * ell y) ∧
      8 * budget Z y ≤ budget Z z ∧ 4 * budget Z (z-1) * reciprocal ℝ y z ≤ budget Z z := by
  rcases lt_or_ge (ell z) 1000 with small | big
  · have le : z ≤ Z := le_of_not_gt fun gt => (not_lt.mpr (far.trans (ell_inc gt.le))) small
    have bd := budget_step hz.le le
    have cap : reciprocal ℝ (z-1) z ≤ 1 := by
      have h := reciprocal_step (z-1)
      rw [Nat.sub_add_cancel hz.le] at h
      exact h
    refine ⟨z-1,by omega,by omega,Or.inl small,bd,?_⟩
    have pos := budget_pos Z (z-1)
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) pos) cap).trans
      (by linarith only [pos,bd])
  · obtain ⟨y,hy,le,lo,hi⟩ := smaller big
    refine ⟨y,hy,le,Or.inr lo,budget_jump le.le big hi,?_⟩
    have bd := mul_le_mul_of_nonneg_left (reciprocal_large le.le big lo)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (budget_pos Z (z-1)))
    linarith only [bd,budget_mono Z (Nat.sub_le z 1)]

theorem uniform (far : 1000 ≤ ell Z) (k z : ℕ) (hz : 1 ≤ z) :
    Osc k z (weight k) (budget Z z) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    rcases hz.eq_or_lt with eq | gt
    · subst z
      exact (start k).mono (budget_low Z 1)
    obtain ⟨y,hy,lt,scale,jump,paid⟩ := descend far gt
    have prev := ih y lt hy
    have early (u v : ℕ) (lo : step k ≤ u) (hi : u ≤ v) (lim : v ≤ cut k z) :=
      short_interval prev lo hi lt.le (fun i _ => weight_pos k i) (short_sum lo hi lim hy lt.le scale)
    have late (u v : ℕ) (lo : cut k z ≤ u) (hi : u ≤ v) :
        ∀ a b : GroupAt k, |mass z a (weight k) u v - mass z b (weight k) u v| ≤
          budget Z y + 2 * budget Z (z-1) * reciprocal ℝ y z := by
      refine long_interval prev (budget_pos Z (z-1)) ((cut_large k hz).trans lo) hi lt.le ?_
      intro p _ le prime
      have pp := prime.one_lt
      have smaller_p := ih (p-1) (by omega) (by omega)
      exact remove_weight (budget_pos Z (z-1))
        (smaller_p.mono (budget_mono Z (Nat.sub_le_sub_right le 1))) lo hi prime le
    have ap : 0 ≤ allowance z := by
      unfold allowance
      have := ell_pos z
      positivity
    have bp := budget_pos Z y
    have dp := budget_pos Z (z-1)
    have both := combine (add_nonneg bp ap) (add_nonneg bp (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) dp) (reciprocal_pos y z))) early late
    exact both.mono (by linarith only [jump,paid,allowance_le Z z])

end Andreev.Tower.Sieve
end
