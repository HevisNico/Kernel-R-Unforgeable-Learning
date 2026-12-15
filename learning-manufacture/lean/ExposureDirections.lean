module

public import ExposureExplicit
public import ExposureCollisionTest

/-! A dyadic bound on the number of face directions. It depends on the
ratio of the ambient dimension to the residual dimension. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {n k d j : ℕ}

theorem direction_count (hk : k ≤ n) (hn : n ≤ k*2^d) :
    (n.choose k:ℝ) ≤ 2^((d+2)*k) := by
  let x := ((2:ℝ)^d)⁻¹
  have hx : 0 ≤ x := by unfold x; positivity
  have he : (n:ℝ)*x ≤ k := by
    rw [show x = _ from rfl,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact_mod_cast hn
  have hu : (x+1)^n ≤ (4:ℝ)^k := by
    calc
      _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp (n*x) := (Real.exp_nat_mul x n).symm
      _ ≤ Real.exp (k*1) := Real.exp_le_exp.mpr (by simpa using he)
      _ ≤ _ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  rw [add_pow] at hu
  have hl := (single_le_sum (f := fun m => x^m * (1:ℝ)^(n-m) * n.choose m)
    (fun m _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))).trans hu
  simp only [x,one_pow,mul_one,inv_pow,← div_eq_inv_mul] at hl
  rw [div_le_iff₀ (by positivity)] at hl
  rw [add_mul,pow_add,pow_mul 2 d,pow_mul 2 2,mul_comm]
  norm_num
  exact hl

theorem graph_cost (hj : 0 < j) (hd : 2*j ≤ 2^d) :
    graphCost (2*j) ≤ (2:ℝ)^((5*d+2)*j) := by
  have he : ((2*j:ℕ):ℝ) ≤ (2:ℝ)^d := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _)
    (show (0:ℝ) ≤ 2^(2*j) by positivity)).trans ?_
  rw [← pow_mul,← pow_add,add_mul,mul_right_comm 5 d,mul_comm (5*j)]
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right
    (Nat.mul_le_mul_left d (by omega)) _)

end Exposure
