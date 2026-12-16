module

public import ArithWeilPowerSums

/-! A polynomial filter on a finite sum of exponentials preserves
its growth rate. Vanishing at all other values isolates a single
reciprocal root, including its multiplicity. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


variable {I : Type} [Fintype I] {a : I → ℂ} {R C : ℝ}

theorem filtered (h : ∀ n : ℕ, ‖∑ i, a i ^ (n+1)‖ ≤ C*R^(n+1)) (s : Finset ℂ) :
    ∃ B : ℝ, ∀ n : ℕ, ‖∑ i, (∏ b ∈ s, (a i-b)) * a i ^ (n+1)‖ ≤ B*R^(n+1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨C,by simpa using h⟩
  | @insert b s hb ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B*R+‖b‖*B,fun n => ?_⟩
    let f := fun (m : ℕ) (i : I) => (∏ z ∈ s, (a i-z))*a i^(m+1)
    have he (i) : (∏ z ∈ insert b s, (a i-z))*a i^(n+1) = f (n+1) i - b*f n i := by
      rw [prod_insert hb]
      unfold f
      rw [pow_succ _ (n+1)]
      ring
    simp only [he,sum_sub_distrib,← mul_sum]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (hB (n+1)) (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg b))).trans_eq ?_
    rw [pow_succ R (n+1)]
    ring

theorem isolated (h : ∀ n : ℕ, ‖∑ i, a i ^ (n+1)‖ ≤ C*R^(n+1)) (i : I) :
    ∃ B : ℝ, ∀ n : ℕ, ‖a i‖^(n+1) ≤ B*R^(n+1) := by
  let s := (univ.image a).erase (a i)
  let t := univ.filter (fun j => a j = a i)
  let c := ∏ z ∈ s, (a i-z)
  have hc : c ≠ 0 := prod_ne_zero_iff.mpr fun z hz =>
    sub_ne_zero.mpr (Ne.symm (mem_erase.mp hz).1)
  have ht : 0 < t.card := card_pos.mpr ⟨i,by simp [t]⟩
  obtain ⟨B,hB⟩ := filtered h s
  refine ⟨B/‖(t.card:ℂ)*c‖,fun n => ?_⟩
  have he : (∑ j, (∏ z ∈ s, (a j-z))*a j^(n+1)) = (t.card:ℂ)*c*a i^(n+1) := by
    rw [← sum_subset (subset_univ t) ?_]
    · rw [mul_assoc (t.card:ℂ),← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hj).2]
    intro j _ hj
    have ha : a j ≠ a i := fun e => hj (mem_filter.mpr ⟨mem_univ _,e⟩)
    have hm : a j ∈ s := mem_erase.mpr ⟨ha,mem_image_of_mem a (mem_univ j)⟩
    rw [prod_eq_zero hm (sub_self _),zero_mul]
  have hh := hB n
  rw [he,norm_mul,norm_pow] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr ht.ne') hc)),mul_comm]
  exact hh

end Arithmetic.Weil
