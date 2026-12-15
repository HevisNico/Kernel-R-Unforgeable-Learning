module

public import ExposureDescriptions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Hoeffding bound with the exact half in the exponent for the absolute
correlation with one fixed predictor against a fair binary sign table. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {X : Type} [Fintype X] [Nonempty X] {ρ : ℝ}

theorem sign_cell (v t : ℝ) (hv : |v| ≤ 1) :
    (𝔼 b : F, Real.exp (t*(v*sign b))) ≤ Real.exp (t^2/2) := by
  have he := Fintype.expect_equiv bit (fun b => Real.exp (t*(v*sign (bit b))))
    (fun z => Real.exp (t*(v*sign z))) (fun _ => rfl)
  have hc : (𝔼 b : Bool, Real.exp (t*(v*sign (bit b)))) = Real.cosh (t*v) := by
    have h₀ : bit false = 0 := by decide
    have h₁ : bit true = 1 := by decide
    simp [expect_eq_sum_div_card,h₀,h₁,sign,Real.cosh_eq,add_comm]
  rw [← he,hc]
  refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_pow]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,one_pow] at hu
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hu) (by norm_num)

omit [Nonempty X] in
theorem sign_mgf (g : X → ℝ) (hg : ∀ i, |g i| ≤ 1) (t : ℝ) :
    (𝔼 f : X → F, Real.exp (t*∑ i, g i*sign (f i))) ≤
      Real.exp (Fintype.card X*(t^2/2)) := by
  simp only [mul_sum,Real.exp_sum]
  have hh : (𝔼 f : X → F, ∏ i, Real.exp (t*(g i*sign (f i)))) =
      ∏ i, 𝔼 v, Real.exp (t*(g i*sign v)) :=
    independent_product (fun i v => Real.exp (t*(g i*sign v)))
  rw [hh,Real.exp_nat_mul]
  simpa only [prod_const,card_univ] using
    prod_le_prod₀ (s := (univ : Finset X))
      (fun i _ => expect_nonneg (s := univ) (fun v _ => (Real.exp_pos (t*(g i*sign v))).le))
      (fun i _ => sign_cell _ _ (hg i))

theorem sign_tail (g : X → ℝ) (hg : ∀ i, |g i| ≤ 1) (hρ : 0 ≤ ρ) :
    prob (fun f : X → F => ρ ≤ |𝔼 i, g i*sign (f i)|) ≤
      2*Real.exp (-(Fintype.card X*ρ^2/2)) := by
  let N := (Fintype.card X:ℝ)
  let W := fun (f : X → F) => ∑ i, g i*sign (f i)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (ρ*(ρ*N)))
  rw [prob,expect_mul,mul_assoc,← Real.exp_add,show
    -(Fintype.card X*ρ^2/2)+ρ*(ρ*N) = Fintype.card X*(ρ^2/2) by unfold N; ring,two_mul]
  have hn := sign_mgf g hg (-ρ)
  rw [neg_sq] at hn
  refine le_trans ?_ (add_le_add (sign_mgf g hg ρ) hn)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro f _
  unfold ind
  split
  next hf =>
    rw [one_mul]
    rw [expect_eq_sum_div_card,card_univ,abs_div,Nat.abs_cast,le_div_iff₀ (by positivity)] at hf
    change ρ*N ≤ |W f| at hf
    change _ ≤ Real.exp (ρ*W f) + Real.exp (-ρ*W f)
    have h' := mul_le_mul_of_nonneg_left hf hρ
    rcases le_total 0 (W f) with hp|hp
    · rw [abs_of_nonneg hp] at h'
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr h') (Real.exp_pos _).le
    rw [abs_of_nonpos hp,mul_neg,← neg_mul] at h'
    exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr h')
  rw [zero_mul]; positivity

end Exposure
