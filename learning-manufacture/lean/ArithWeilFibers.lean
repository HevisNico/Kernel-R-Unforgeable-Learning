module

public import ArithWeilRecurrence
public import Mathlib.FieldTheory.Minpoly.ConjRootClass
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Basic

/-! Each monic irreducible of degree d contributes d elements
to the extension of degree r exactly when d divides r. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Module
variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] {f : K[X]}

omit [IsGalois K L] [Fintype L] in
theorem splits_iff (hf : Irreducible f) :
    (f.map (algebraMap K L)).Splits ↔ f.natDegree ∣ finrank K L := by
  refine ⟨hf.natDegree_dvd_finrank,fun hd => ?_⟩
  have he := Polynomial.map_dvd (algebraMap K L) (hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd)
  have hn := FiniteField.X_pow_card_pow_sub_X_ne_zero L
    (finrank_pos (R := K) (M := L)).ne' (Finite.one_lt_card (α := K))
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X] at he
  refine Splits.of_dvd ?_ hn he
  rw [← Module.natCard_eq_pow_finrank]
  exact splits_X_pow_nat_card_sub_X

theorem fiber
    (hm : f.Monic) (hf : Irreducible f) :
    (univ.filter (fun x : L => minpoly K x = f)).card =
      if f.natDegree ∣ finrank K L then f.natDegree else 0 := by
  by_cases hd : f.natDegree ∣ finrank K L
  · rw [ite_eq_left hd]
    have he : univ.filter (fun x : L => minpoly K x = f) = (f.aroots L).toFinset := by
      ext x
      rw [mem_filter,Multiset.mem_toFinset,mem_aroots]
      constructor
      · rintro ⟨_,rfl⟩
        exact ⟨hf.ne_zero,minpoly.aeval _ _⟩
      intro hx
      exact ⟨mem_univ _,by simpa only [hm.leadingCoeff,map_one,one_mul] using
        (minpoly.Irreducible.eq_minpoly hf hx.2).symm⟩
    rw [he,Multiset.toFinset_card_of_nodup (nodup_roots (PerfectField.separable_of_irreducible hf).map),
      ← ((splits_iff hf).mpr hd).natDegree_eq_card_roots,natDegree_map]
  rw [ite_eq_right hd,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨_,rfl⟩ := mem_filter.mp hx
  apply hd
  exact Polynomial.Irreducible.natDegree_dvd_finrank hf ((inferInstance : Normal K L).splits x)

end Arithmetic.Weil
