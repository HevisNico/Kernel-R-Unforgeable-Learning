module

public import ArithWeilMixedOrbit

/-! The quadratic character pulls back by the norm. Surjectivity provides a nonsquare witness. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [FiniteDimensional K L] [DecidableEq K] [DecidableEq L]

theorem quadratic_norm (ho : ringChar K ≠ 2) (x : L) :
    quadraticChar K (Algebra.norm K x) = quadraticChar L x := by
  have hs (y : L) (hy : quadraticChar L y = 1) :
      quadraticChar K (Algebra.norm K y) = 1 := by
    have hz : y ≠ 0 := by intro h; simp [h] at hy
    apply (quadraticChar_one_iff_isSquare (mt (Algebra.norm_eq_zero_iff (R := K)).mp hz)).mpr
    exact ((quadraticChar_one_iff_isSquare hz).mp hy).map (Algebra.norm K)
  by_cases hx : x = 0
  · simp [hx]
  rcases quadraticChar_dichotomy hx with h|h
  · exact (hs x h).trans h.symm
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one ho
  obtain ⟨b,rfl⟩ := FiniteField.norm_surjective K L a
  have hb : b ≠ 0 := by intro h; simp [h] at ha
  have hm : quadraticChar L b = -1 := (quadraticChar_dichotomy hb).resolve_left (by
    intro he
    rw [hs b he] at ha
    norm_num at ha)
  have he := hs (b*x) (by rw [map_mul,hm,h]; norm_num)
  rw [map_mul,map_mul,ha] at he
  rw [h]
  linarith

theorem mixed_orbit [IsGalois K L] {J : Type} [Fintype J] (ho : ringChar K ≠ 2)
    (v : J → K) (ψ : AddChar K ℂ) (x : L) :
    mixedWeight v ψ (orbitPoly K x) =
      ψ (Algebra.trace K L x) * (quadraticChar L (∏ j, (x - algebraMap K L (v j))) : ℂ) := by
  simp only [mixedWeight,orbit_trace,orbit_norm,← map_prod,quadratic_norm ho]

end Arithmetic.Weil
