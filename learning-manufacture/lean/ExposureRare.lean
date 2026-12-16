module

public import ExposureInverseRates

/-! For a fixed suffix tree the leaf tables are independent. An exponential
weight for each exceptional leaf gives the maximal-subset factor exactly. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {L Y Z J : Type} [Fintype L] [Nonempty L] [Fintype Y] [Nonempty Y]
  [Fintype Z] [Fintype J] {η H : ℝ}

theorem exceptional_rows {p : Y → Prop} (hp : prob p ≤ Real.exp (-H))
    (hH : 0 ≤ H) (η : ℝ) :
    prob (fun g : L → Y => η < prob (fun i => p (g i))) ≤
      (2:ℝ)^Fintype.card L * Real.exp (-(η*Fintype.card L*H)) := by
  let w := fun y => Real.exp (H*ind (p y))
  have hs : (𝔼 y, w y) ≤ 2 := by
    have hh (y) : w y ≤ 1 + Real.exp H * ind (p y) := by
      unfold w ind
      split <;> simp
    refine (expect_le_expect (fun y _ => hh y)).trans ?_
    rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
    have he := mul_le_mul_of_nonneg_left hp (Real.exp_pos H).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,prob] at he
    linarith
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (by positivity),prob,expect_mul]
  have hu (g : L → Y) : ind (η < prob (fun i => p (g i))) * Real.exp (η*Fintype.card L*H) ≤
      ∏ i, w (g i) := by
    simp only [w,← Real.exp_sum,← mul_sum]
    unfold ind
    split
    next he =>
      rw [one_mul,Real.exp_le_exp,mul_comm _ H]
      rw [prob,expect_eq_sum_div_card,card_univ,lt_div_iff₀ (by positivity)] at he
      exact mul_le_mul_of_nonneg_left he.le hH
    rw [zero_mul]; positivity
  refine (expect_le_expect (fun g _ => hu g)).trans ?_
  rw [independent_product (fun _ : L => w),prod_const,card_univ]
  exact pow_le_pow_left₀ (expect_nonneg (fun _ _ => (Real.exp_pos _).le)) hs _

def row (e : J ≃ L × Z) (f : J → Y) (i : L) (z : Z) := f (e.symm (i,z))

theorem rows {p : (Z → Y) → Prop} (hp : prob p ≤ Real.exp (-H))
    (hH : 0 ≤ H) (η : ℝ) (e : J ≃ L × Z) :
    prob (fun f => η < prob (fun i => p (row e f i))) ≤
      (2:ℝ)^Fintype.card L * Real.exp (-(η*Fintype.card L*H)) := by
  let E : (J → Y) ≃ (L → Z → Y) :=
    (Equiv.arrowCongr e (Equiv.refl Y)).trans (Equiv.curry L Z Y)
  refine le_trans (le_of_eq ?_) (exceptional_rows (L := L) hp hH η)
  exact Fintype.expect_equiv E _ _ fun _ => rfl

end Exposure
