module

public import ArithAdvantage

/-! Relate success probability to signed correlation. Charge a late stop by
the actual elapsed time on that input and tape, without independence assumptions. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {X Ω : Type} [Fintype X] [Nonempty X] [Fintype Ω]

def success (μ : Ω → ℝ) (f : X → F) (J : Ω → X → F) :=
  ∑ c, μ c * prob (fun x => f x = J c x)

def elapsed (μ : Ω → ℝ) (τ : Ω → X → ℕ) :=
  ∑ c, μ c * 𝔼 x, (τ c x:ℝ)

theorem signed_success (μ : Ω → ℝ) (hμ : ∑ c, μ c = 1) (f : X → F) (J : Ω → X → F) :
    2*success μ f J - 1 = ∑ c, μ c * 𝔼 x, sign (f x)*sign (J c x) := by
  have he (u v : F) : sign u*sign v = 2*ind (u = v)-1 := by
    rcases cases_bit u with rfl|rfl <;> rcases cases_bit v with rfl|rfl <;> norm_num [sign,ind]
  simp only [he,expect_sub_distrib,Fintype.expect_const,← mul_expect,mul_sub,mul_one,
    sum_sub_distrib,hμ,success,prob,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem clock_transfer (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (f : X → F) (J : Ω → X → F) (τ : Ω → X → ℕ) (T : ℕ)
    (w : Ω → X → ℝ) (hw : ∀ c x, |w c x| ≤ 1)
    (halt : ∀ c x, τ c x ≤ T → w c x = sign (J c x))
    {ε : ℝ} (hh : |∑ c, μ c * 𝔼 x, sign (f x)*w c x| ≤ ε) :
    (2*success μ f J - 1 - ε)*T ≤ 2*elapsed μ τ := by
  have he (c x) : (sign (f x)*sign (J c x) - sign (f x)*w c x)*T ≤ 2*(τ c x:ℝ) := by
    by_cases h : τ c x ≤ T
    · rw [halt c x h,sub_self,zero_mul]; positivity
    have hl := le_of_lt (show (T:ℝ) < τ c x by exact_mod_cast not_le.mp h)
    have h₁ := (le_abs_self (sign (f x)*sign (J c x))).trans (by
      simp [abs_mul,abs_sign] : |sign (f x)*sign (J c x)| ≤ 1)
    have h₂ : -(sign (f x)*w c x) ≤ 1 :=
      (neg_le_abs _).trans (by simpa only [abs_mul,abs_sign,one_mul] using hw c x)
    exact (mul_le_mul_of_nonneg_right (by linarith : sign (f x)*sign (J c x) -
      sign (f x)*w c x ≤ 2) (Nat.cast_nonneg T)).trans (by linarith)
  rw [signed_success μ hμ]
  refine le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (le_trans (le_abs_self _) hh) _) (Nat.cast_nonneg _)) ?_
  rw [← sum_sub_distrib,sum_mul,elapsed,mul_sum]
  apply sum_le_sum
  intro c _
  rw [← mul_sub,mul_assoc,mul_left_comm 2,← expect_sub_distrib,expect_mul]
  conv_rhs => rw [mul_expect]
  exact mul_le_mul_of_nonneg_left (expect_le_expect (fun x _ => he c x)) (hu c)

end Arithmetic
