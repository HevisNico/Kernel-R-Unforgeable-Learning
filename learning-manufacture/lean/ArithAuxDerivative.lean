module

public import ArithAuxiliary

/-! Clear the denominator in each derivative before evaluating it.
Powers of the Frobenius variable are constant under differentiation. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p B : ℕ} [Fact p.Prime]

def jet (f : (ZMod p)[X]) (a : Key p B) : ℕ → (ZMod p)[X]
  | 0 => X^a.2.2.val
  | r+1 => f * derivative (jet f a r) +
      (C (exponent a : ZMod p) - C (r : ZMod p)) * derivative f * jet f a r

theorem power_rule (f : (ZMod p)[X]) (n : ℕ) :
    f * derivative (f^n) = C (n : ZMod p) * f^n * derivative f := by
  cases n with
  | zero => simp
  | succ n => rw [derivative_pow,Nat.add_sub_cancel,pow_succ]; ring

theorem frobenius_rule (j : ℕ) : derivative (((X : (ZMod p)[X])^p)^j) = 0 := by
  rw [derivative_pow,derivative_X_pow]
  simp

theorem jet_identity (f : (ZMod p)[X]) (a : Key p B) (r : ℕ) :
    f^r * (derivative^[r] (term f a)) =
      (X^p)^a.2.1.val * f^exponent a * jet f a r := by
  induction r with
  | zero => simp only [pow_zero,one_mul,Function.iterate_zero_apply,term,jet]; ring
  | succ r ih =>
    have hh := congrArg (fun z => f * derivative z) ih
    simp only [derivative_mul,frobenius_rule,zero_mul,zero_add,mul_add] at hh
    have hl := power_rule f r
    have hu := power_rule f (exponent a)
    rw [Function.iterate_succ_apply',pow_succ,jet]
    linear_combination hh - (derivative^[r] (term f a)) * hl + (X^p)^a.2.1.val * jet f a r * hu -
      (C (r : ZMod p) * derivative f) * ih

end CharacterSum

end Arithmetic
