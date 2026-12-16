module

public import ArithEpochScale

/-! The binomial density loss is paid in every direction before
taking the cube root of order two to the number of directions. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds ProbeBounds.Time
namespace Epochs
variable {d n k b m : ℕ} {u v : ℝ} {I : Type} [Fintype I]

theorem panels (hh : 2^margin d k*b ≤ Fintype.card I+1-b) :
    (2:ℝ)^(margin d k*b) ≤ Fintype.card (Panel I b) := by
  simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ]
  rw [pow_mul]
  exact_mod_cast many _ hh

theorem pay (hb : 0 < b) (hl : b ≤ m) (hm : m ≤ n) (hr : n ≤ 2^(k+3)*(m+1-b))
    (hu : u ≤ (2:ℝ)^(2*d)/2^(margin d k*b))
    (hv : v ≤ (2:ℝ)^(2*d)/2^(margin d k*b)) :
    u+v ≤ (ratio n m b ^ d * (1/2^b))^(2^d) := by
  have ht := price_lower hl hm hr
  refine (add_le_add hu hv).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht d) (by positivity)) (2^d))
  rw [← add_div,← two_mul,← pow_succ',div_pow,one_pow,div_mul_div_comm,one_mul,
    div_pow,one_pow,← pow_mul,← pow_add,← pow_mul,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [show ((k+3)*b*d+b)*2^d = price d k*b by unfold price; ring]
  unfold margin
  rw [add_assoc (price d k),add_mul (price d k)]
  have := Nat.le_mul_of_pos_right (2*d+1) hb
  omega

theorem fraction {s : ℕ} (hh : 2^margin d k*b ≤ Fintype.card I+1-b)
    (hs : s ≤ 2^(2*d)) :
    (s:ℝ)/Fintype.card (Panel I b) ≤ (2:ℝ)^(2*d)/2^(margin d k*b) :=
  (div_le_div_of_nonneg_right (by exact_mod_cast hs : (s:ℝ) ≤ 2^(2*d)) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (panels hh))

end Epochs

end Arithmetic
