module

public import ArithWeilGrowth
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! Finite sets of monic polynomials and of possible prime factors.
All counting is over the base field. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K : Type} [Field K] [Fintype K] {N n : ℕ} {P Q f g : K[X]}

def box (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  univ.image (fun a : Fin (n+1) → K => ∑ i, monomial i.val (a i))

theorem mem_box (hp : P.natDegree ≤ n) : P ∈ box K n := by
  refine mem_image.mpr ⟨fun i => P.coeff i.val,mem_univ _,?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i))]
  simp only [← C_mul_X_pow_eq_monomial]
  exact (as_sum_range_C_mul_X_pow' P (by omega : P.natDegree < n+1)).symm

def monics (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  (box K n).filter (fun P => P.Monic ∧ P.natDegree = n)

def primes (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  (box K n).filter (fun f => f.Monic ∧ Irreducible f ∧ f.natDegree ≤ n)

theorem mem_monics : P ∈ monics K n ↔ P.Monic ∧ P.natDegree = n :=
  mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_box h.2.le,h⟩⟩

theorem mem_primes : f ∈ primes K n ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ≤ n :=
  mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_box h.2.2,h⟩⟩

theorem monics_zero (K : Type) [Field K] [Fintype K] : monics K 0 = {1} := by
  ext p
  rw [mem_monics,mem_singleton]
  exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2,by rintro rfl; simp⟩

def totals (w : K[X] → ℂ) (n : ℕ) := ∑ p ∈ monics K n, w p

theorem totals_zero {w : K[X] → ℂ} (h : w 1 = 1) : totals w 0 = 1 := by
  simp [totals,monics_zero,h]

end Arithmetic.Weil
