module

public import ArithWeilPoleRough

/-! Lifting the binary mask by relative trace preserves its
nontriviality. The corresponding orbit weight is the value of the
additive rational character on the extension, with zero at each pole. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Exposure
variable {K J : Type} [Field K] {s : Finset J} {v : J → K} {i j : J} [Algebra F K] {c : J → K} {χ : Mask K}
variable [Fintype K] {L : Type} [Field L] [Fintype L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L] [Algebra F L] [IsScalarTower F K L]

def lifted (L : Type) [Field L] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    (χ : Mask K) : Mask L := χ.comp ((Algebra.trace K L).restrictScalars F)

omit [Fintype K] [Fintype L] in
theorem lifted_ne (hχ : χ ≠ 0) : lifted L χ ≠ 0 := by
  intro he
  apply hχ
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := Algebra.trace_surjective K L x
  exact DFunLike.congr_fun he y

theorem pole_orbit (s : Finset J) (v c : J → K) (χ : Mask K) (x : L) :
    poleWeight s v c χ (orbitPoly K x) =
      if ∀ j ∈ s, x+algebraMap K L (v j) ≠ 0 then
        (sign (lifted L χ (∑ j ∈ s, algebraMap K L (c j)*(x+algebraMap K L (v j))⁻¹)) : ℂ)
      else 0 := by
  have he (j) : algebraMap K L (v j) - x = x + algebraMap K L (v j) := by
    rw [sub_eq_add_neg,Arithmetic.neg_self,add_comm]
  have hh : regular s v (orbitPoly K x) ↔ ∀ j ∈ s, x+algebraMap K L (v j) ≠ 0 := by
    simp only [regular,orbit_nonzero,he]
  rw [poleWeight,hh]
  split
  · rename_i h
    have hu : polePhase s v c (orbitPoly K x) =
        Algebra.trace K L (∑ j ∈ s, algebraMap K L (c j)*(x+algebraMap K L (v j))⁻¹) := by
      rw [polePhase,map_sum]
      apply sum_congr rfl
      intro j hj
      rw [orbit_slope x _ (by rw [he]; exact h j hj),he,← Algebra.smul_def,map_smul,smul_eq_mul]
    rw [hu]
    rfl
  rfl

end Arithmetic.Weil
