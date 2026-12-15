module

public import SharpTime

/-! Multiplicative binomial tails for uniform sampling with replacement. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H m : ℕ}

def hits (S : Finset I) (x : Fin H → I) : ℝ := ∑ j, if x j ∈ S then 1 else 0

def mean (n m H : ℕ) : ℝ := H * ((m:ℝ)/n)

theorem moment (S : Finset I) (a : ℝ) :
    (𝔼 x : Fin H → I, Real.exp (a * hits S x)) ≤
      Real.exp (mean (Fintype.card I) S.card H * (Real.exp a - 1)) := by
  let f (i : I) := Real.exp (a * (if i ∈ S then 1 else 0))
  have eq : (𝔼 x : Fin H → I, Real.exp (a * hits S x)) = (𝔼 i, f i)^H := by
    simp only [hits,Finset.mul_sum,Real.exp_sum,Finset.expect_eq_sum_div_card,
      Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow]
    have p := Fintype.prod_sum (κ := fun _ : Fin H => I) (fun _ i => f i)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at p
    rw [p]
  have e : (𝔼 i, f i) = (S.card/(Fintype.card I:ℝ)) * (Real.exp a - 1) + 1 := by
    rw [← frequency,Finset.expect_mul,← Fintype.expect_const (ι := I) (1:ℝ)]
    simp only [Fintype.expect_const]
    have z (i : I) : f i = (if i ∈ S then (1:ℝ) else 0) * (Real.exp a - 1) + 1 := by
      unfold f; split <;> simp
    simp_rw [z,Finset.expect_add_distrib,Fintype.expect_const]
  rw [eq,mean,mul_assoc,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => (Real.exp_pos _).le)
    (e.le.trans (Real.add_one_le_exp _)) _

theorem upper (S : Finset I) (hs : S.card ≤ m) :
    prob (fun x : Fin H → I => 2 * mean (Fintype.card I) m H ≤ hits S x) ≤
      Real.exp (-mean (Fintype.card I) m H / 3) := by
  let u := mean (Fintype.card I) m H
  have a : Real.exp (1/2) ≤ 5/3 := by
    have e : Real.exp (1/2)^2 = Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9]
  have b : mean (Fintype.card I) S.card H ≤ u := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)) (by positivity)
  apply le_of_mul_le_mul_right _ (Real.exp_pos u)
  rw [Sampling.indicator,Finset.expect_mul,← Real.exp_add]
  refine le_trans ?_ ((moment (H := H) S (1/2)).trans (Real.exp_le_exp.mpr ?_))
  · apply Finset.expect_le_expect
    intro x _
    split
    next h => rw [one_mul]; exact Real.exp_le_exp.mpr (by unfold u; linarith)
    rw [zero_mul]; positivity
  unfold u at *
  nlinarith [show 0 ≤ mean (Fintype.card I) S.card H by unfold mean; positivity]

theorem lower (S : Finset I) (hs : 4*m ≤ S.card) :
    prob (fun x : Fin H → I => ¬ 2 * mean (Fintype.card I) m H ≤ hits S x) ≤
      Real.exp (-mean (Fintype.card I) m H / 3) := by
  let u := mean (Fintype.card I) m H
  have a : Real.exp (-(1/2)) ≤ 5/8 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    have e : Real.exp (1/2)^2 = Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9,Real.exp_pos (1/2)]
  have b : 4*u ≤ mean (Fintype.card I) S.card H := by
    unfold u mean
    rw [mul_left_comm,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hs)
      (by positivity)) (by positivity)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-u))
  rw [Sampling.indicator,Finset.expect_mul,← Real.exp_add]
  refine le_trans ?_ ((moment (H := H) S (-(1/2))).trans (Real.exp_le_exp.mpr ?_))
  · apply Finset.expect_le_expect
    intro x _
    split
    next h => rw [one_mul]; exact Real.exp_le_exp.mpr (by unfold u; linarith)
    rw [zero_mul]; positivity
  unfold u at *
  nlinarith [show 0 ≤ mean (Fintype.card I) S.card H by unfold mean; positivity]

end ProbeBounds.Time.Small
