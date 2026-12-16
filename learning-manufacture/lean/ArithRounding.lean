module

public import ArithDyadic

/-! Padding to equal block lengths preserves the failure exponent in the
arithmetic theorem, even if the horizon is not divisible by the number of blocks. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {n k r B m : ℕ}

def deviation (n k : ℕ) := 3*(n:ℝ)/(8*2^k)
def exponent (k : ℕ) := (2:ℝ)^(2*k)/(8*(k:ℝ)^2)

theorem blocks (hk : 0 < k) (hr : 0 < r) (hs : 4*r ≤ n) :
    ∃ B, 0 < B ∧ k*n ≤ r*B ∧ 4*(r*B) ≤ (4*k+1)*n ∧ 2*(r*B) ≤ 3*(k*n) := by
  refine ⟨k*n/r+1,Nat.succ_pos _,?_⟩
  have he := Nat.lt_div_mul_add (a := k*n) hr
  have hu := Nat.div_mul_le_self (k*n) r
  have hl : n ≤ k*n := Nat.le_mul_of_pos_left _ hk
  rw [mul_comm r,add_mul,one_mul,add_mul (4*k),mul_assoc]
  omega

theorem floor_deviation (hm : m = n/2^(k+1)) :
    m+deviation n k ≤ 7*(n:ℝ)/(8*2^k) := by
  have hh : (m:ℝ)*2^(k+1) ≤ n := by exact_mod_cast (hm ▸ Nat.div_mul_le_self n (2^(k+1)) :
    m*2^(k+1) ≤ n)
  rw [pow_succ] at hh
  unfold deviation
  field_simp
  linarith

theorem failure_bound (hk : 0 < k) (hr : r = 2^(4*k)) (hb : 0 < B)
    (hu : 2*(r*B) ≤ 3*(k*n)) :
    failure r B (deviation n k) ≤ 2*Real.exp (-(exponent k)) := by
  have hp : (0:ℝ) < r := by rw [hr]; positivity
  have hs : 2*((r:ℝ)*B) ≤ 3*((k:ℝ)*n) := by exact_mod_cast hu
  have hc : (2:ℝ)^(2*k)*(2^k)^2 = r := by
    rw [hr,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add,show 2*k+k*2 = 4*k by omega]
  unfold failure
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,neg_div,neg_le_neg_iff,exponent,deviation]
  field_simp
  have he := pow_le_pow_left₀ (by positivity) hs 2
  have hh := congrArg (fun x : ℝ => 4*x*r*B^2) hc
  nlinarith only [he,hh]

end Arithmetic
