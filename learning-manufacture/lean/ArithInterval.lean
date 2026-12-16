module

public import ArithPrefix

/-! Partition a residue interval into full blocks of one fixed length and
a single short tail. Removing the zero residue costs at most one summand. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {M p : ℕ} {ε : ℝ}

theorem full_blocks (g : ℕ → ℝ) (hh : ∀ d, |∑ i ∈ range M, g (M*d+i)| ≤ M*ε)
    (d : ℕ) : |∑ i ∈ range (M*d), g i| ≤ (M*d:ℕ)*ε := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (hh d))

theorem initial_interval (g : ℕ → ℝ) (hu : ∀ i, |g i| ≤ 1) (he : 0 ≤ ε)
    (hM : 0 < M) (hh : ∀ d, |∑ i ∈ range M, g (M*d+i)| ≤ M*ε) (p : ℕ) :
    |∑ i ∈ range p, g i| ≤ p*ε + M := by
  have hl := full_blocks g hh (p/M)
  have ht : |∑ i ∈ range (p%M), g (M*(p/M)+i)| ≤ (M:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hu _)).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast (Nat.mod_lt p hM).le
  conv_lhs => rw [← Nat.div_add_mod p M,sum_range_add]
  exact (abs_add_le _ _).trans (add_le_add (hl.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le p M) he)) ht)

theorem drop_zero (g : ℕ → ℝ) (hu : ∀ i, |g i| ≤ 1) (hp : 1 < p)
    {t : ℝ} (hh : |∑ i ∈ range p, g i| ≤ t) :
    |(∑ i ∈ (range p).erase 0, g i)/(p-1:ℝ)| ≤ (t+1)/(p-1:ℝ) := by
  have hv : (1:ℝ) < p := by exact_mod_cast hp
  rw [abs_div,abs_of_pos (sub_pos.mpr hv)]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hv).le
  rw [← sum_erase_add _ _ (mem_range.mpr (by omega : 0 < p))] at hh
  have hs := abs_sub_le ((∑ i ∈ (range p).erase 0, g i) + g 0) 0 (g 0)
  rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] at hs
  exact hs.trans (add_le_add hh (hu _))

end Arithmetic
