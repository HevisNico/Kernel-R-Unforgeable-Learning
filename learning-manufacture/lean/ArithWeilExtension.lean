module

public import ArithWeilFibers

/-! The extension sum evaluates the weight on the minimal
polynomial raised to its relative multiplicity. Group elements by
this minimal polynomial to identify the prime-power packets. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Module
variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] {f : K[X]}

def orbitPoly (K : Type) [Field K] [Algebra K L] (x : L) :=
  (minpoly K x)^(finrank K L/(minpoly K x).natDegree)

theorem moment_extension (w : K[X] → ℂ) :
    moment w (finrank K L) = ∑ x : L, w (orbitPoly K x) := by
  have hh (x : L) (_ : x ∈ univ) : minpoly K x ∈ primes K (finrank K L) :=
    mem_primes.mpr ⟨minpoly.monic (.of_finite _ _),minpoly.irreducible (.of_finite _ _),
      minpoly.natDegree_le x⟩
  let c := fun p : K[X] => w (p^(finrank K L/p.natDegree))
  change moment w (finrank K L) = ∑ x : L, c (minpoly K x)
  rw [← sum_fiberwise_of_maps_to' hh c,moment]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hm,hf,_⟩ := mem_primes.mp hp
  rw [sum_const,nsmul_eq_mul,fiber hm hf,packet]
  split <;> simp [c]

omit [Fintype K] [Fintype L] [IsGalois K L] in
theorem orbit_monic (x : L) : (orbitPoly K x).Monic := (minpoly.monic (.of_finite _ _)).pow _

omit [Fintype K] [Fintype L] in
theorem orbit_degree (x : L) : (orbitPoly K x).natDegree = finrank K L := by
  rw [orbitPoly,natDegree_pow,mul_comm]
  exact Nat.mul_div_cancel' (Polynomial.Irreducible.natDegree_dvd_finrank
    (minpoly.irreducible (.of_finite K x)) ((inferInstance : Normal K L).splits x))

end Arithmetic.Weil
