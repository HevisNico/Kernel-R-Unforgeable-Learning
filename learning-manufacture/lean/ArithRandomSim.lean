module

public import ArithRandomPair

/-! Recover all weighted families in expectation and take the even power
after averaging the signs. The cube on the right is unchanged. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {S V A Z : Type} [Fintype S] [DecidableEq S] [AddCommGroup V] [Fintype V]
  [Fintype A] [Fintype Z] {π₀ : ℝ} (D : S → RandomPair V A Z π₀)

omit [Fintype V] in
theorem restore_pair (x : V) :
    (𝔼 r : S → Z, 𝔼 z : S × Bool → A, ∏ j : S × Bool, (D j.1).test (r j.1) j.2 x (z j)) =
      (π₀^2)^Fintype.card S * ∏ i, (D i).value x := by
  have he (r : S → Z) :
      (𝔼 z : S × Bool → A, ∏ j : S × Bool, (D j.1).test (r j.1) j.2 x (z j)) =
        ∏ j : S × Bool, 𝔼 a, (D j.1).test (r j.1) j.2 x a := by
    convert independent_product (fun j : S × Bool => (D j.1).test (r j.1) j.2 x) using 2
    congr 1
    exact Subsingleton.elim _ _
  simp_rw [he,Fintype.prod_prod_type]
  rw [average_prod (fun i r => ∏ b, 𝔼 a, (D i).test r b x a)]
  simp_rw [RandomPair.mean,prod_mul_distrib,prod_const,card_univ]

theorem random_recover (f : V → ℝ) :
    (𝔼 r, 𝔼 x, 𝔼 z, f (x + offset (shifts D) z) * ∏ j, paired D r x j z) =
      (π₀^2)^Fintype.card S * (𝔼 x, f x * ∏ i, (D i).value x) := by
  let T := fun (x : V) (z : S × Bool → A) =>
    f x * (𝔼 r : S → Z, ∏ j : S × Bool, (D j.1).test (r j.1) j.2 x (z j))
  have he (z) : (𝔼 x, T (x+offset (shifts D) z) z) = 𝔼 x, T x z :=
    Fintype.expect_equiv (Equiv.addRight (offset (shifts D) z)) _ _ (fun _ => rfl)
  rw [expect_comm]
  simp_rw [avg_swap (X := S → Z) (A := S × Bool → A),← mul_expect,paired_eq]
  change (𝔼 x, 𝔼 z, T (x+offset (shifts D) z) z) = _
  rw [expect_comm]
  simp_rw [he]
  rw [expect_comm,mul_expect]
  apply expect_congr rfl
  intro x _
  unfold T
  rw [← mul_expect,expect_comm,restore_pair]
  ring

theorem random_simultaneous [Nonempty Z] [Nonempty A] (f : V → ℝ) :
    ((π₀^2)^Fintype.card S * (𝔼 x, f x * ∏ i, (D i).value x))^(2^(Fintype.card S*2)) ≤
      𝔼 z, 𝔼 w, cube f (dirs (shifts D) z w) := by
  rw [← random_recover]
  refine (avg_pow _ _).trans (expect_le univ_nonempty ?_)
  intro r _
  simpa only [Fintype.card_prod,Fintype.card_bool] using
    translated (shifts D) f (paired D r) (paired_omits D r)

end Arithmetic
