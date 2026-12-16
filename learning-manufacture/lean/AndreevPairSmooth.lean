module

public import AndreevPairAbel
public import AndreevTowerWindow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Smoothing a logarithmic square main term

Summation by parts transfers a uniform estimate on ordinary initial
segments to the exponentially weighted sum. The estimates below only
use finite sums, including at the upper endpoint of the window.
-/

@[expose] public section
noncomputable section
namespace Andreev.Moments
open Finset

def point (s : ℝ) (i : ℕ) := s * Real.log i
def kernel (s : ℝ) (i : ℕ) := Real.exp (-(point s i))

theorem log_rise : Monotone (fun i : ℕ => Real.log i) := by
  intro i j hij
  change Real.log i ≤ Real.log j
  rcases Nat.eq_zero_or_pos i with he|hi
  · rw [he, Nat.cast_zero, Real.log_zero]
    exact Tower.log_nat j
  · exact Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)

theorem log_step (i : ℕ) : Real.log (i+1 : ℕ) - Real.log i ≤ 1 := by
  rcases Nat.eq_zero_or_pos i with he|hi
  · simp [he]
  have pos : 0 < (i:ℝ) := by exact_mod_cast hi
  have large : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i from hi)
  have succ : 0 < ((i+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  rw [← Real.log_div succ.ne' pos.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos succ pos)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ pos, Nat.cast_add, Nat.cast_one]
  linarith only [large]

theorem tangent_exp (x y : ℝ) :
    (1 + (y-x)) * Real.exp (-y) ≤ Real.exp (-x) := by
  have eq : Real.exp (y-x) * Real.exp (-y) = Real.exp (-x) := by
    rw [← Real.exp_add, show y-x + -y = -x by ring]
  exact (mul_le_mul_of_nonneg_right
    ((add_comm _ _).trans_le (Real.add_one_le_exp (y-x))) (Real.exp_pos _).le).trans_eq eq

theorem logarithmic {s : ℝ} (hs : 0 < s) : Mesh (point s) (kernel s) s := by
  have inc : Monotone (point s) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (log_rise h) hs.le
  refine ⟨by simp [point], by simp [kernel, point], by simp [kernel, point],
    fun _ => (Real.exp_pos _).le,
    fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg (inc h)), inc, ?_, ?_, ?_⟩
  · intro i
    unfold point
    rw [← mul_sub]
    exact mul_le_of_le_one_right hs.le (log_step i)
  · intro i
    exact tangent_exp _ _
  · intro i
    rw [sub_eq_add_neg, neg_sub]
    exact tangent_exp _ _

theorem tail {x : ℝ} (lo : 100 ≤ x) (hi : x ≤ 202) :
    |primitive x (Real.exp (-x))| ≤ 1 / 10^40 := by
  have big : (10:ℝ)^43 ≤ Real.exp x := by
    have e : (27:ℝ)/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have p := pow_le_pow_left₀ (by norm_num) e 100
    rw [← Real.exp_nat_mul] at p
    have le : ((100:ℕ) : ℝ) * 1 ≤ x := by simpa using lo
    exact le_trans (by norm_num : (10:ℝ)^43 ≤ (27/10)^100)
      (p.trans (Real.exp_le_exp.mpr le))
  unfold primitive
  rw [abs_of_nonneg (mul_nonneg (show 0 ≤ 2*(1+x) by linarith only [lo])
    (Real.exp_pos (-x)).le),
    Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [hi, big]

theorem smooth {s : ℝ} (pos : 0 < s) (tiny : s ≤ 1/10^46)
    (n : ℕ) (lo : 100 ≤ point s n) (hi : point s n ≤ 202) (f : ℕ → ℝ)
    (partial_bound : ∀ i ≤ n, |(∑ j ∈ range i, f j) - point s i^2| ≤ 1/10^40) :
    |(∑ i ∈ range n, kernel s (i+1) * f i) - 2| ≤ tolerance := by
  have key := (logarithmic pos).transfer n hi f _ partial_bound
  have small := mul_le_mul_of_nonneg_left hi pos.le
  have last : |primitive (point s n) (kernel s n)| ≤ 1/10^40 := tail lo hi
  unfold tolerance
  rw [abs_le] at key last ⊢
  constructor <;> linarith only [key.1, key.2, last.1, last.2, small, tiny]

end Andreev.Moments
end
