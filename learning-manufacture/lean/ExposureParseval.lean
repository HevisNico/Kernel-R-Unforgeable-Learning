module

public import ExposureWalsh

/-! Parseval and the statistical error of a small-bias table. Passing to
signs on the event keeps the factor one half in the statistical distance. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open scoped ProbeBounds.Sampling
variable {V X : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype X] [Nonempty X]

def coeff (b : V → ℝ) (l : Mask V) := 𝔼 v, b v * sign (l v)

theorem inversion (b : V → ℝ) (v : V) :
    (∑ l, coeff b l * sign (l v)) = b v := by
  simp only [coeff,expect_mul,sum_avg,mul_assoc,← mul_sum,mask_sum]
  simp [expect_eq_sum_div_card,mul_ite,Fintype.card_ne_zero]

theorem parseval (b : V → ℝ) : ∑ l, coeff b l ^ 2 = 𝔼 v, b v ^ 2 := by
  have he (l) : coeff b l ^ 2 = 𝔼 v, b v * (coeff b l * sign (l v)) := by
    conv => lhs; rw [sq]; rhs; unfold coeff
    rw [mul_expect]
    exact expect_congr rfl fun v _ => by ring
  simp_rw [he,sum_avg,← mul_sum,inversion,sq]

theorem Bias.test {g : X → V} {β : ℝ} (h : Bias g β) (b : V → ℝ)
    (hb : ∀ v, b v ^ 2 = 1) :
    ((𝔼 x, b (g x)) - 𝔼 v, b v)^2 ≤ (Fintype.card V-1:ℝ) * β^2 := by
  let d := fun l : Mask V => (𝔼 x, sign (l (g x))) - 𝔼 v, sign (l v)
  have he : (𝔼 x, b (g x)) - (𝔼 v, b v) = ∑ l, coeff b l * d l := by
    simp only [d,mul_sub,sum_sub_distrib,mul_expect,sum_avg,inversion]
  have hc : ∑ l, coeff b l ^ 2 = 1 := by rw [parseval]; simp_rw [hb,Fintype.expect_const]
  have hd : (∑ l, (d l)^2) ≤ (Fintype.card V-1:ℝ) * β^2 := by
    have hz : d 0 = 0 := by simp [d,sign_zero]
    rw [← sum_erase_add _ _ (mem_univ (0 : Mask V)),hz,zero_pow (by decide : 2 ≠ 0),add_zero]
    refine le_trans (sum_le_sum (g := fun _ => β^2) ?_) ?_
    · intro l hl
      have ne := (mem_erase.mp hl).1
      unfold d
      rw [cancel_mask ne,sub_zero]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h l ne) 2
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,mask_count,
      Nat.cast_sub (Fintype.card_pos (α := V)),Nat.cast_one]
  rw [he]
  refine le_trans (sum_mul_sq_le_sq_mul_sq _ _ _) ?_
  rw [hc,one_mul]
  exact hd

theorem Bias.event {g : X → V} {β : ℝ} (h : Bias g β) (P : V → Prop) :
    prob (fun x => P (g x)) ≤ prob P + Real.sqrt ((Fintype.card V-1:ℝ)*β^2)/2 := by
  let b := fun v => 2 * ind (P v) - 1
  have hs : ∀ v, b v ^ 2 = 1 := by intro v; unfold b ind; split <;> norm_num
  have he := (Real.le_sqrt_of_sq_le (h.test b hs))
  simp only [b,expect_sub_distrib,← mul_expect,Fintype.expect_const] at he
  unfold prob
  linarith

end Exposure
