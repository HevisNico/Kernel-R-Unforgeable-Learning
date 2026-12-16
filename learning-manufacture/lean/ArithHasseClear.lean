module

public import ArithAuxRoots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Expand

/-! Each Hasse derivative of order r loses at most r copies of a
polynomial factor. This is valid in arbitrary characteristic. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K]

theorem clear (g P : K[X]) (a r : ℕ) :
    g^a ∣ g^r * hasseDeriv r (g^a * P) := by
  induction a generalizing r with
  | zero => simp
  | succ a ih =>
    rw [pow_succ' g a,mul_assoc g (g^a) P,hasseDeriv_mul,mul_sum]
    apply Finset.dvd_sum
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    rw [← he,pow_add,mul_mul_mul_comm]
    apply mul_dvd_mul _ (ih _)
    by_cases hz : ij.1 = 0
    · simp [hz]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hz) _

theorem mult {P : K[X]} (hp : P ≠ 0) {x : K} {D : ℕ}
    (h : ∀ r < D, eval x (hasseDeriv r P) = 0) : D ≤ P.rootMultiplicity x := by
  have hh : X^D ∣ taylor x P := by
    rw [X_pow_dvd_iff]
    intro r hr
    rw [taylor_coeff,h r hr]
  obtain ⟨Q,hq⟩ := hh
  refine (le_rootMultiplicity_iff hp).mpr ⟨taylor (-x) Q,?_⟩
  have he := congrArg (taylor (-x)) hq
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_X_pow,
    map_neg,sub_eq_add_neg] using he

end BinarySum

end Arithmetic
