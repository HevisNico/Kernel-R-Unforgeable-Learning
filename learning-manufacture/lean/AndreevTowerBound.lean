module

public import AndreevSieveSquare

/-! # The polynomial least-prime bound for the tower

One cutoff works for every level, including zero. The discrepancy
at Y = q² gives the two-prime symmetry formula. The weighted
three-product argument then supplies a prime in the identity class.
-/

@[expose] public section
namespace Andreev.Tower

theorem distribution : Distribution := by
  obtain ⟨Z,hZ⟩ := Sieve.cutoff_exists
  refine ⟨2,Sieve.finalConstant Z,0,by norm_num,Sieve.final_pos Z,fun k _ => ?_⟩
  exact ⟨step k ^ 2,Sieve.square_large k,(Sieve.square_log k).le,Sieve.square_bound hZ⟩

theorem symmetry : Symmetry := distribution.bounds.symmetry

/-- A least-prime bound of Linnik type for the residue one and the
moduli 12 times a power of three, with absolute constants. -/
theorem linnik : ∃ c L, Estimate c L := distribution.estimate

/-- The scan used by both programs stops within one polynomial,
uniformly in the wire count and the extra lower bound. -/
theorem field_bound : ∃ c L, ∀ v b, field v b ≤ c * (12 * (528768 * (v+b+1)^3)^2)^L := by
  obtain ⟨c,L,bound⟩ := linnik
  exact ⟨c,L,polynomial bound⟩

end Andreev.Tower
