module

public import ExposureTree
public import Mathlib.Data.Fintype.BigOperators

/-! A finite exponential estimate for independent, centred entries. No measure
space is needed. The index and output types can be any finite alphabets. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]

omit [Nonempty Y] in
theorem sum_avg (f : X → Y → ℝ) :
    (∑ x, 𝔼 y, f x y) = 𝔼 y, ∑ x, f x y := by
  simp only [expect_eq_sum_div_card,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem exp_cell (u : Y → ℝ) (hu : ∀ y, |u y| ≤ 1) (hz : (𝔼 y, u y) = 0)
    {t : ℝ} (ht : |t| ≤ 1) :
    (𝔼 y, Real.exp (t*u y)) ≤ Real.exp (t^2) := by
  have hb (y : Y) : Real.exp (t*u y) ≤ t^2 + t*u y + 1 := by
    have h : |t*u y| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu y)
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at h'
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans ht))).2]
  refine (expect_le_expect (fun y _ => hb y)).trans ?_
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,hz,mul_zero,add_zero,
    Fintype.expect_const,Fintype.expect_const]
  exact Real.add_one_le_exp _

omit [Nonempty Y] in
theorem independent_product (w : X → Y → ℝ) :
    (𝔼 f : X → Y, ∏ x, w x (f x)) = ∏ x, 𝔼 y, w x y := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fun,Nat.cast_pow,
    prod_div_distrib,prod_const]
  rw [Fintype.prod_sum (κ := fun _ : X => Y) w]

theorem exp_score (u : X → Y → ℝ) (hu : ∀ x y, |u x y| ≤ 1)
    (hz : ∀ x, (𝔼 y, u x y) = 0) {t : ℝ} (ht : |t| ≤ 1) :
    (𝔼 f : X → Y, Real.exp (t * ∑ x, u x (f x))) ≤ Real.exp (Fintype.card X * t^2) := by
  simp only [mul_sum,Real.exp_sum]
  rw [independent_product (fun x y => Real.exp (t*u x y)),Real.exp_nat_mul]
  have h := prod_le_prod₀ (s := (univ : Finset X))
    (fun x _ => expect_nonneg (s := univ) (fun y _ => (Real.exp_pos (t*u x y)).le))
    (fun x _ => exp_cell _ (hu x) (hz x) ht)
  simpa only [prod_const,card_univ] using h

/-- The good table is chosen after all tests have been counted. -/
theorem simultaneous {B : Type} [Fintype B] (u : B → X → Y → ℝ)
    (hu : ∀ b x y, |u b x y| ≤ 1) (hz : ∀ b x, (𝔼 y, u b x y) = 0)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hsize : 2 * (Fintype.card B : ℝ) < Real.exp (Fintype.card X * ε^2 / 4)) :
    ∃ f : X → Y, ∀ b, |∑ x, u b x (f x)| ≤ Fintype.card X * ε := by
  let t := ε/2
  let N := (Fintype.card X : ℝ)
  let a := fun b (f : X → Y) => ∑ x, u b x (f x)
  let W := fun b f => Real.exp (t * a b f) + Real.exp (-t * a b f)
  have ht : |t| ≤ 1 := by unfold t; rw [abs_of_pos (by positivity)]; linarith
  have hb (b : B) : (𝔼 f, W b f) ≤ 2 * Real.exp (N * t^2) := by
    unfold W a
    rw [expect_add_distrib,two_mul]
    refine add_le_add (exp_score _ (hu b) (hz b) ht) ?_
    simpa only [neg_sq] using exp_score _ (hu b) (hz b)
      (show |-t| ≤ 1 by rw [abs_neg]; exact ht)
  have hw : (𝔼 f, ∑ b, W b f) < Real.exp (t * (N * ε)) := by
    rw [← sum_avg W]
    refine lt_of_le_of_lt (sum_le_sum (fun b _ => hb b)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_comm _ (2:ℝ)]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hsize (Real.exp_pos _))
    rw [← Real.exp_add]
    congr 1
    unfold t N
    ring
  by_contra! h
  refine hw.not_ge ?_
  refine le_trans (Fintype.expect_const (ι := X → Y) _).symm.le ?_
  apply expect_le_expect
  intro f _
  obtain ⟨b,hb'⟩ := h f
  refine le_trans ?_ (single_le_sum (f := fun b => W b f)
    (fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mem_univ b))
  have p : 0 ≤ t := by unfold t; positivity
  change N * ε < |a b f| at hb'
  unfold W
  rcases le_total 0 (a b f) with hp|hp
  · rw [abs_of_nonneg hp] at hb'
    exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hb'.le p)) (Real.exp_pos _).le
  rw [abs_of_nonpos hp] at hb'
  refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
  rw [neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left hb'.le p

end Exposure
