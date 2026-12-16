module

public import ArithWeilMixedTwo

/-! Descent to linear polynomials gives the complete mixed sum bound for all primes, with no restriction on the number of distinct shifts. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


theorem mixed_bound (p : ℕ) [Fact p.Prime] : MixedBound p := by
  by_cases ho : p = 2
  · subst p
    exact mixed_two
  intro J _ _ c hc ψ
  let v := fun j => -c j
  have hv : Function.Injective v := fun _ _ he => hc (neg_injective he)
  have hr : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; exact ho
  have hh := descend (mixed_mul v ψ) (mixed_one v ψ) (mixed_degree hr hv ψ)
    (mixed_uniform ho hv ψ)
  simpa only [v,mixed_linear,ZMod.card] using hh

end Arithmetic.Weil
