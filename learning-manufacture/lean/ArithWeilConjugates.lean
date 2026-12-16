module

public import ArithWeilExtension

/-! The Galois conjugates occur with equal multiplicity. This
gives a linear factorization of the orbit polynomial in the extension. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Module
variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] {f : K[X]}

omit [Fintype K] [Fintype L] in
theorem same_card (x y : L) (hy : minpoly K y = minpoly K x) :
    (univ.filter fun σ : Gal(L/K) => σ x = y).card =
      (univ.filter fun σ : Gal(L/K) => σ x = x).card := by
  obtain ⟨τ,hτ⟩ := isConjRoot_iff_exists_algEquiv.mp (isConjRoot_def.mpr hy)
  refine card_bij' (fun σ _ => σ.trans τ.symm) (fun σ _ => σ.trans τ) ?_ ?_ ?_ ?_
  · intro σ h
    simp [(mem_filter.mp h).2,← hτ]
  · intro σ h
    simp [(mem_filter.mp h).2,hτ]
  · intro σ _
    ext z
    simp
  intro σ _
  ext z
  simp

theorem orbit_map (x : L) :
    (orbitPoly K x).map (algebraMap K L) =
      ∏ σ : Gal(L/K), (X - C (σ x)) := by
  let s := univ.filter (fun y : L => minpoly K y = minpoly K x)
  let m := (univ.filter (fun σ : Gal(L/K) => σ x = x)).card
  have hh (σ : Gal(L/K)) (_ : σ ∈ univ) : σ x ∈ s :=
    mem_filter.mpr ⟨mem_univ _,isConjRoot_def.mp (isConjRoot_of_algEquiv' _ _)⟩
  have hc := minpoly.irreducible (.of_finite K x)
  have he : s.card = (minpoly K x).natDegree := by
    unfold s
    rw [fiber (minpoly.monic (.of_finite _ _)) hc,
      ite_eq_left (Polynomial.Irreducible.natDegree_dvd_finrank hc ((inferInstance : Normal K L).splits x))]
  have hn : finrank K L = (minpoly K x).natDegree*m := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card,← card_univ,
      card_eq_sum_card_fiberwise (f := fun σ : Gal(L/K) => σ x) (t := s) (fun _ h => hh _ h)]
    rw [sum_congr rfl (fun y hy => same_card x y (mem_filter.mp hy).2),sum_const,he,smul_eq_mul]
  have hs : (minpoly K x).map (algebraMap K L) = ∏ y ∈ s, (X-C y) := by
    have hu := ConjRootClass.minpoly.map_eq_prod (ConjRootClass.mk K x)
    rw [ConjRootClass.minpoly_mk] at hu
    rw [hu]
    apply prod_congr _ fun _ _ => rfl
    ext y
    simp [s,ConjRootClass.mem_carrier,← ConjRootClass.minpoly_injective.eq_iff]
  rw [orbitPoly,Polynomial.map_pow,hs,hn,Nat.mul_div_cancel_left _ (minpoly.natDegree_pos
    (.of_finite _ _)),← prod_fiberwise_of_maps_to' hh (fun y => X - C y),← prod_pow]
  apply prod_congr rfl
  intro y hy
  rw [prod_const,same_card x y (mem_filter.mp hy).2]

end Arithmetic.Weil
