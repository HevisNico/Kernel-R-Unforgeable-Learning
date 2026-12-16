module

public import ArithPairs

/-! Recovery of the original weighted average from independent paired
samples. This estimate makes no assumption on common unread coordinates. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {S V A : Type} [Fintype S] [DecidableEq S] [AddCommGroup V] [Fintype V]
  [Fintype A] [Nonempty A] {π₀ δ : ℝ} (D : S → Pairing V A π₀)

omit [Nonempty A] in
theorem recover (f : V → ℝ) :
    (𝔼 x, 𝔼 z, f (x + offset (slots D) z) * ∏ j, factor D x j z) =
      (π₀^2)^Fintype.card S * (𝔼 x, f x * ∏ i, (D i).value x) := by
  simp_rw [factor_eq]
  let T := fun (x : V) (z : S × Bool → A) =>
    f x * ∏ j : S × Bool, (D j.1).test j.2 x (z j)
  have he (z) : (𝔼 x, T (x+offset (slots D) z) z) = 𝔼 x, T x z :=
    Fintype.expect_equiv (Equiv.addRight (offset (slots D) z)) _ _ (fun _ => rfl)
  change (𝔼 x, 𝔼 z, T (x+offset (slots D) z) z) = _
  rw [expect_comm]
  simp_rw [he]
  rw [expect_comm,mul_expect]
  apply expect_congr rfl
  intro x _
  unfold T
  rw [← mul_expect]
  have e : (𝔼 z : S × Bool → A, ∏ j : S × Bool, (D j.1).test j.2 x (z j)) =
      ∏ j : S × Bool, 𝔼 a, (D j.1).test j.2 x a := by
    convert independent_product (fun j : S × Bool => (D j.1).test j.2 x) using 2
    congr 1
    exact Subsingleton.elim _ _
  rw [e,Fintype.prod_prod_type]
  simp_rw [Pairing.mean,prod_mul_distrib,prod_const,card_univ]
  ring

theorem simultaneous (f : V → ℝ) :
    ((π₀^2)^Fintype.card S * (𝔼 x, f x * ∏ i, (D i).value x))^(2^(Fintype.card S*2)) ≤
      𝔼 z, 𝔼 w, cube f (dirs (slots D) z w) := by
  simpa only [recover,Fintype.card_prod,Fintype.card_bool] using
    translated (slots D) f (factor D) (factor_omits D)

theorem simultaneous_bound {f : V → ℝ} (hf : Cancels (S × Bool) f δ) (hd : 0 ≤ δ) :
    ((π₀^2)^Fintype.card S * (𝔼 x, f x * ∏ i, (D i).value x))^(2^(Fintype.card S*2)) ≤
      δ + ((2^(Fintype.card S*2)-1:ℕ):ℝ)/Fintype.card A := by
  refine (simultaneous D f).trans ?_
  simpa only [Fintype.card_prod,Fintype.card_bool] using
    hf.average hd (slots D) (fun i => (D i.1).inj)

end Arithmetic
