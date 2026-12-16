module

public import ExposureTransfer

/-! Variance-sensitive concentration for one labelled tree and simultaneous
control over all suffix trees of an independent table. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {X Y J O : Type} [Fintype X] [Fintype Y] [Nonempty Y]
  {ν t a : ℝ} {e k : ℕ}

structure Centered (u : O → Y → ℝ) (ν : ℝ) : Prop where
  bounded : ∀ o y, |u o y| ≤ 1
  mean : ∀ o, (𝔼 y, u o y) = 0
  variance : ∀ o, (𝔼 y, u o y ^ 2) ≤ ν

theorem Centered.mgf {u : O → Y → ℝ} (h : Centered u ν) (o : O)
    (ht : |t| ≤ 1) :
    (𝔼 y, Real.exp (t * u o y)) ≤ Real.exp (ν * t^2) := by
  have he (y) : Real.exp (t*u o y) ≤ (u o y)^2 * t^2 + t*u o y + 1 := by
    have h' : |t*u o y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.bounded _ _)).trans ht
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h')).2
    rw [mul_pow,mul_comm (t^2)] at this
    linarith
  refine (expect_le_expect (s := univ) (fun y _ => he y)).trans ?_
  rw [expect_add_distrib,expect_add_distrib,← expect_mul,← mul_expect,h.mean,mul_zero,
    add_zero,Fintype.expect_const]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (h.variance o) (sq_nonneg _)) _).trans
    (Real.add_one_le_exp _)

theorem Centered.product {u : O → Y → ℝ} (h : Centered u ν) (b : X → O)
    (ht : |t| ≤ 1) :
    (𝔼 f : X → Y, Real.exp (t * ∑ x, u (b x) (f x))) ≤
      Real.exp (Fintype.card X * (ν*t^2)) := by
  simp only [mul_sum,Real.exp_sum]
  rw [independent_product (fun x y => Real.exp (t*u (b x) y)),Real.exp_nat_mul]
  have he := prod_le_prod₀ (s := (univ : Finset X))
    (fun x _ => expect_nonneg (s := univ) (fun y _ => (Real.exp_pos (t*u (b x) y)).le))
    (fun x _ => h.mgf (b x) ht)
  simpa only [prod_const,card_univ] using he

theorem Centered.tail [Nonempty X] {u : O → Y → ℝ} (h : Centered u ν)
    (b : X → O) (ht : 0 ≤ t) (ht' : t ≤ 1) (a : ℝ) :
    prob (fun f : X → Y => a < |𝔼 x, u (b x) (f x)|) ≤
      2 * Real.exp (Fintype.card X * (ν*t^2 - t*a)) := by
  let N := (Fintype.card X:ℝ)
  let W := fun (f : X → Y) => ∑ x, u (b x) (f x)
  have he : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (N*(t*a)))
  rw [prob,expect_mul,mul_assoc,← Real.exp_add,show
    (Fintype.card X:ℝ)*(ν*t^2-t*a)+N*(t*a) = N*(ν*t^2) by unfold N; ring,two_mul]
  have hn := h.product b (show |-t| ≤ 1 by rw [abs_neg]; exact he)
  rw [neg_sq] at hn
  refine le_trans ?_ (add_le_add (h.product b he) hn)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro f _
  unfold ind
  split
  next hf =>
    rw [one_mul]
    rw [expect_eq_sum_div_card,card_univ,abs_div,Nat.abs_cast,lt_div_iff₀ (by positivity)] at hf
    change a*N < |W f| at hf
    change _ ≤ Real.exp (t*W f) + Real.exp (-t*W f)
    have h' := mul_le_mul_of_nonneg_left hf.le ht
    rw [show t*(a*N) = N*(t*a) by ring] at h'
    rcases le_total 0 (W f) with hp|hp
    · rw [abs_of_nonneg hp] at h'
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr h') (Real.exp_pos _).le
    rw [abs_of_nonpos hp,mul_neg,← neg_mul] at h'
    exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr h')
  rw [zero_mul]; positivity

def risk (L M k q : ℕ) (ν t a : ℝ) : ℝ :=
  (q*(k+2:ℝ))^L * (2 * Real.exp (M * (ν*t^2-t*a)))

theorem family_tail [Nonempty X] {u : O → Y → ℝ} (h : Centered u ν)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (a : ℝ) (B : Finset (X → O)) :
    prob (fun f : X → Y => ∃ b ∈ B, a < |𝔼 z, u (b z) (f z)|) ≤
      B.card * (2 * Real.exp (Fintype.card X * (ν*t^2-t*a))) := by
  exact union_bound B (fun b (f : X → Y) => a < |𝔼 z, u (b z) (f z)|)
    (fun _ hx => hx) (fun b _ => h.tail b ht ht' a)

end Exposure
