module

public import ArithHasseScale
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Algebra.CharP.Algebra

/-! Represent every nonzero binary linear mask by a nonzero trace
coefficient. The explicit binary trace then matches the numerator. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] [Fintype K] [Algebra F K] {n : ℕ}

theorem mask_trace {χ : Mask K} (hχ : χ ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∀ x, χ x = Algebra.trace F K (a*x) := by
  have ht : Algebra.trace F K ≠ 0 := by
    intro he
    have hu := (traceForm_nondegenerate F K).1 (1:K)
    simp_rw [Algebra.traceForm_apply,he] at hu
    exact one_ne_zero (hu (by simp))
  obtain ⟨a,ha⟩ := represent ht χ
  refine ⟨a,?_,fun x => (DFunLike.congr_fun ha x).symm⟩
  intro hz
  apply hχ
  rw [← ha,hz]
  ext x
  simp [scale]

theorem eval_trace (hn : Module.finrank F K = n+1) (f g : K[X])
    (x : K) (hg : g.eval x ≠ 0) :
    (numerator f g n).eval x =
      g.eval x^(2^n)*algebraMap F K (Algebra.trace F K (f.eval x/g.eval x)) := by
  rw [evaluate f g n hg,FiniteField.algebraMap_trace_eq_sum_pow,hn,Nat.card_eq_fintype_card,
    ZMod.card]

end BinarySum

end Arithmetic
