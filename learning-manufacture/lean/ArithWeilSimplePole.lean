module

public import ArithWeilPoleOrbit

/-! The off-pole character sum has the sharp coefficient 2m−1
for every nonempty set of m distinct simple poles, with arbitrary
nonzero residues and every nontrivial binary mask. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Exposure
variable {K J : Type} [Field K] {s : Finset J} {v : J → K} {i j : J} [Algebra F K] {c : J → K} {χ : Mask K}
variable [Fintype K]

theorem pole_uniform (hs : s.Nonempty) (hv : Set.InjOn v s)
    (hc : ∀ j ∈ s, c j ≠ 0) (hχ : χ ≠ 0) :
    Uniform (poleWeight s v c χ) (193*s.card) := by
  intro L _ _ _ _ _
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi := FaithfulSMul.algebraMap_injective K L
  have hv' : Set.InjOn (fun j => algebraMap K L (v j)) s :=
    fun j hj k hk he => hv hj hk (hi he)
  have hc' (j) (hj : j ∈ s) : algebraMap K L (c j) ≠ 0 :=
    (map_ne_zero_iff _ hi).mpr (hc j hj)
  simp only [pole_orbit,← sum_filter,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact rough_off hs hv' hc' (lifted_ne hχ)

theorem simple_pole_bound (K : Type) [Field K] [Fintype K] [Algebra F K] :
    SimplePoleBound K := by
  intro J s v c χ hs hv hc hχ
  obtain ⟨i,hi⟩ := hs
  have hh := descend (pole_mul s v c χ) (pole_unit s v c χ) (pole_degree hv hi (hc i hi) hχ)
    (pole_uniform ⟨i,hi⟩ hv hc hχ)
  simp only [pole_linear,← sum_filter,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at hh
  have he := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  rwa [Nat.cast_sub (by omega : 1 ≤ 2*s.card),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hh

end Arithmetic.Weil
