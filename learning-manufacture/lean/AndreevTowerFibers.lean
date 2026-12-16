module

public import AndreevTowerMoments

/-! # Comparison of the first moment with four fixed progressions

Each prime contributes to at most one unit class, which determines its
residue modulo 12. This allows upper estimates to include prime powers
and to drop both cutoffs.
-/

@[expose] public section
namespace Andreev.Tower
open Finset Moments

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k : ℕ}

theorem projected {p : ℕ} {x : GroupAt k} (e : (p : ZMod (step k)) = x.val) :
    (p : ZMod 12) = (project k x).val := by
  change _ = ZMod.castHom (show 12 ∣ step k from dvd_mul_right _ _) (ZMod 12) x.val
  rw [← e, map_natCast]

theorem fiber_bound (k X : ℕ) (h : Small) (w z : ℕ → K)
    (pos : ∀ p, 0 ≤ z p)
    (le : ∀ p : ℕ, p.Prime → (p : ZMod 12) = h.val → w p ≤ z p) :
    ∑ x ∈ fiber (project k) h, weights k X w x ≤ ∑ p ∈ range (X+1), z p := by
  unfold weights
  simp_rw [sum_filter (fun p : ℕ => p.Prime ∧ (p : ZMod (step k)) = _) w]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  by_cases ok : ∃ x ∈ fiber (project k) h, p.Prime ∧ (p : ZMod (step k)) = x.val
  · obtain ⟨x, hx, hp, eq⟩ := ok
    rw [sum_eq_single_of_mem x hx, ite_eq_left ⟨hp,eq⟩]
    · exact le p hp (by rw [projected eq, (mem_fiber _ _ _).mp hx])
    · intro y _ ne
      exact ite_eq_right fun e => ne (Units.ext (e.2.symm.trans eq))
  · rw [sum_eq_zero]
    · exact pos p
    · exact fun x hx => ite_eq_right fun e => ok ⟨x,hx,e⟩

theorem mass_of_fibers (k X : ℕ) (w : ℕ → K)
    (le : ∀ h, ∑ x ∈ fiber (project k) h, weights k X w x ≤
      ((1+tolerance)/4) * (Fintype.card (GroupAt k) : K)) :
    ∑ x, weights k X w x ≤ (1+tolerance) * (Fintype.card (GroupAt k) : K) := by
  have aux := sum_le_sum (s := univ) (fun h _ => le h)
  rw [sum_const, nsmul_eq_mul, card_univ, small_card] at aux
  unfold fiber at aux
  rw [sum_fiberwise] at aux
  push_cast at aux
  linarith only [aux]

theorem fixed_of_fibers (k X : ℕ) (w : ℕ → K)
    (le : ∀ h, ∑ x ∈ fiber (project k) h, weights k X w x ≤
      ((1+tolerance)/4) * (Fintype.card (GroupAt k) : K)) (h : Small) :
    ∑ x ∈ fiber (project k) h, weights k X w x ≤ 2/5 * (Fintype.card (GroupAt k) : K) := by
  exact (le h).trans (mul_le_mul_of_nonneg_right
    (by unfold tolerance; norm_num) (Nat.cast_nonneg _))

end Andreev.Tower
