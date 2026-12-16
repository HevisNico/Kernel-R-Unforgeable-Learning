module

public import ArithWindows

/-! Iterate the frequency estimate on the actual prime grid. A single
rounding factor suffices at the finest level, regardless of the window count. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p : ℕ} [Fact p.Prime]

def windowProduct (p l : ℕ) [Fact p.Prime] (s : Finset ℕ) (i d r : ℕ) :=
  ∏ j ∈ range (l*d), discount p l s r (i+j)

theorem windowProduct_nonneg (s : Finset ℕ) (l i d r : ℕ) :
    0 ≤ windowProduct p l s i d r :=
  prod_nonneg fun _ _ => discount_nonneg _ _ _

theorem windowProduct_step (s : Finset ℕ) (l i d r : ℕ) :
    windowProduct p l s i (d+1) r =
      (∏ j ∈ range l, discount p l s r (i+j)) * windowProduct p l s (i+l) d r := by
  rw [windowProduct,Nat.mul_succ,add_comm (l*d),prod_range_add]
  simp only [windowProduct,add_assoc]

theorem grid_sum (s : Finset ℕ) (l d i y : ℕ) (hi : 2^(i+l*d) ≤ p) :
    (∑ r ∈ bucket p i y, windowProduct p l s i d r) ≤
      3*p/2^i*(4*((l:ℝ)+1))^d := by
  have hp := (Fact.out : p.Prime).pos
  induction d generalizing i y with
  | zero =>
    simp only [mul_zero,add_zero] at hi
    simpa [windowProduct] using bucket_size hp hi y
  | succ d ih =>
    rw [Nat.mul_succ,add_comm (l*d),← add_assoc] at hi
    have hc : ∀ r ∈ bucket p i y, subBin p i l r ∈ range (2^l) :=
      fun r _ => mem_range.mpr (subBin_lt hp i l r)
    rw [← sum_fiberwise_of_maps_to hc]
    let T := 3*(p:ℝ)/2^(i+l)*(4*((l:ℝ)+1))^d
    have hz (z) (h : z ∈ range (2^l)) :
        (∑ r ∈ bucket p i y with subBin p i l r = z, windowProduct p l s i (d+1) r) ≤
          envelope (2^l) z*T := by
      let S := (bucket p i y).filter fun r => subBin p i l r = z
      have hh : S ⊆ bucket p (i+l) (2^l*y+z) := by
        intro r hr
        obtain ⟨hu,he⟩ := mem_filter.mp hr
        obtain ⟨hr',hy⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hr',by rw [refine_bin hp,he,hy]⟩
      have ht : ∑ r ∈ S, windowProduct p l s (i+l) d r ≤ T :=
        (sum_le_sum_of_subset_of_nonneg hh (fun r _ _ => windowProduct_nonneg _ _ _ _ _)).trans
          (ih (i+l) _ hi)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (envelope_pos (mem_range.mp h)))
      rw [mul_sum]
      apply sum_le_sum
      intro r hr
      rw [windowProduct_step,← (mem_filter.mp hr).2]
      exact mul_le_mul_of_nonneg_right (window _ _ _ _) (windowProduct_nonneg _ _ _ _ _)
    refine (sum_le_sum hz).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (envelope_sum l) (by unfold T; positivity : 0 ≤ T)).trans ?_
    unfold T
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_succ]
    apply le_of_eq
    field_simp

theorem grid (s : Finset ℕ) (l d : ℕ) (hi : 2^(l*d) ≤ p) :
    (∑ r ∈ range p, ∏ i ∈ range (l*d), discount p l s r i) ≤ 3*p*(4*((l:ℝ)+1))^d := by
  have he : bucket p 0 0 = range p := by
    refine filter_true_of_mem fun r hr => ?_
    simp [bin,Nat.div_eq_of_lt (mem_range.mp hr)]
  have hh := grid_sum s l d 0 0 (by simpa using hi)
  simpa only [he,windowProduct,zero_add,pow_zero,div_one] using hh

end Arithmetic
