module

public import ArithChanges

/-! Finite bounded differences on fair independent bits. The deviation is
measured from the actual mean and the variance proxy is the number of bits times the squared change. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Function
variable {J : Type} [Fintype J] [DecidableEq J] {B : ℝ} {f : (J → Bool) → ℝ}

theorem bit_mgf (t : ℝ) (s : Finset J) (hf : BoundedChanges B f)
    (hs : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y) :
    (𝔼 x, Real.exp (t*f x)) ≤ Real.exp (s.card*(t^2*B^2/8)+t*(𝔼 x, f x)) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he (x) := hs x (fun _ => false) (by simp)
    simp [he]
  | @insert i s hi ih =>
    have hm (x y : J → Bool) (hp : ∀ j ∈ s, x j = y j) : smooth i f x = smooth i f y := by
      apply expect_congr rfl
      intro a _
      apply hs
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp
      simp [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction),hp _ hj]
    rw [resample_at i (fun x => Real.exp (t*f x))]
    refine (expect_le_expect (fun x _ => pair_exp (fun a => f (update x i a)) (hf i x) t)).trans ?_
    rw [← mul_expect]
    refine (mul_le_mul_of_nonneg_left (ih (smooth_bound hf i) hm) (by positivity)).trans_eq ?_
    rw [← Real.exp_add,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [resample_at i f]
    unfold smooth
    congr 1
    ring

theorem differences (hf : BoundedChanges B f) (hb : 0 < B) (hj : 0 < Fintype.card J)
    {a v : ℝ} (hv : 0 ≤ v) (ha : a+v ≤ 𝔼 x, f x) :
    prob (fun x => f x < a) ≤ Real.exp (-(2*v^2)/(Fintype.card J*B^2)) := by
  let t := -(4*v)/(Fintype.card J*B^2)
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp; positivity) (by positivity)
  have hm := bit_mgf t univ hf (fun x y h => congrArg f (funext fun j => h j (mem_univ _)))
  rw [card_univ] at hm
  have he (x) : ind (f x < a) * Real.exp (t*a) ≤ Real.exp (t*f x) := by
    unfold ind
    split
    next hx => rw [one_mul]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.le ht)
    rw [zero_mul]; positivity
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*a))
  rw [prob,expect_mul,← Real.exp_add]
  refine (expect_le_expect (fun x _ => he x)).trans (hm.trans (Real.exp_le_exp.mpr ?_))
  refine (add_le_add_right (mul_le_mul_of_nonpos_left ha ht) _).trans_eq ?_
  unfold t
  field_simp
  ring

end Arithmetic
