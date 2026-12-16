module

public import ExposureEdges
public import ExposureMaximum

/-! One repeated Cauchy–Schwarz step for real factors that omit one slot.
The two new values in that slot are sampled independently. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Function
variable {X I A : Type} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
  [Fintype A] [Nonempty A]

theorem avg_pow (f : X → ℝ) (d : ℕ) :
    (𝔼 x, f x)^(2^d) ≤ 𝔼 x, (f x)^(2^d) := by
  cases d with
  | zero => simp
  | succ d => rw [pow_succ']; exact even_avg _ _

omit [Nonempty X] [Nonempty A] in
theorem avg_swap (f : X → A → ℝ) :
    (𝔼 x, 𝔼 a, f x a) = 𝔼 a, 𝔼 x, f x a := expect_comm _ _ _

theorem drop_slot (i : I) (K g : (I → A) → ℝ)
    (hu : ∀ z, |g z| ≤ 1) (hg : ∀ z a, g (update z i a) = g z) :
    (𝔼 z, K z * g z)^2 ≤ 𝔼 a, 𝔼 b, 𝔼 z, K (update z i a)*K (update z i b) := by
  rw [resample_at i (fun z => K z * g z)]
  simp_rw [hg,← expect_mul]
  refine (even_avg _ 1).trans ?_
  have h (z : I → A) : ((𝔼 a, K (update z i a)) * g z)^2 ≤
      𝔼 a, 𝔼 b, K (update z i a)*K (update z i b) := by
    simp_rw [← mul_expect,← expect_mul]
    rw [mul_pow,← sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hu z) 2)
  refine (expect_le_expect (fun z _ => h z)).trans_eq ?_
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem eliminate (i : I) (K g : (I → A) → ℝ)
    (hu : ∀ z, |g z| ≤ 1) (hg : ∀ z a, g (update z i a) = g z) (d : ℕ) :
    (𝔼 z, K z * g z)^(2^(d+1)) ≤
      𝔼 a, 𝔼 b, (𝔼 z, K (update z i a)*K (update z i b))^(2^d) := by
  rw [pow_succ',pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (drop_slot i K g hu hg) _).trans
    ((avg_pow _ d).trans ?_)
  exact expect_le_expect fun _ _ => avg_pow _ d

end Arithmetic
