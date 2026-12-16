module

public import AndreevPairBins

/-! # Rectangular and product cutoffs

When m ≤ X the extra conditions p,r ≤ X have no effect on a sum with
pr ≤ m. At larger m they can only decrease a positive sum.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

variable {K : Type} [Field K] {k : ℕ} {X n : ℕ}

theorem primes_mono (a : GroupAt k) (h : X ≤ n) : primesIn X a ⊆ primesIn n a :=
  filter_subset_filter _ (range_mono (Nat.succ_le_succ h))

theorem primes_cut (a : GroupAt k) {p : ℕ} (h : p ∈ primesIn X a)
    (out : p ∉ primesIn n a) : n < p := by
  by_contra! e
  exact out (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e), (mem_filter.mp h).2⟩)

def sectionSum (X : ℕ) (a : GroupAt k) (u v : ℕ → K) (n : ℕ) :=
  box X a u v (fun j => if j ≤ n then 1 else 0)

theorem sectionSum_eq (X : ℕ) (a : GroupAt k) (u v : ℕ → K) (n : ℕ) :
    ∑ i ∈ range n, bin X a u v i = sectionSum X a u v n := by
  simpa only [one_mul, sectionSum] using box_expansion X a u v (fun _ => 1) n

theorem sectionSum_congr (a : GroupAt k) {u v u' v' : ℕ → K}
    (hu : ∀ p ≤ X, u p = u' p) (hv : ∀ p ≤ X, v p = v' p) (n : ℕ) :
    sectionSum X a u v n = sectionSum X a u' v' n := by
  unfold sectionSum box
  congr 1
  · exact sum_congr rfl fun p hp => by rw [hu p (in_box hp).2]
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun p hp => sum_congr rfl fun r hr => by
      rw [hv p (in_box hp).2, hv r (in_box hr).2]

theorem sectionSum_shrink (a : GroupAt k) (u v : ℕ → K) (h : n ≤ X) :
    sectionSum X a u v n = sectionSum n a u v n := by
  unfold sectionSum box
  dsimp only
  congr 1
  · symm
    apply sum_subset (primes_mono a h)
    intro p hp out
    rw [ite_eq_right (not_le.mpr (primes_cut a hp out)), mul_zero]
  · apply sum_congr rfl
    intro x _
    calc
      _ = ∑ p ∈ primesIn n x, ∑ r ∈ primesIn X (a/x),
          v p * v r * if p*r ≤ n then 1 else 0 := by
        symm
        apply sum_subset (primes_mono x h)
        intro p hp out
        apply sum_eq_zero
        intro r hr
        have big := (primes_cut x hp out).trans_le (Nat.le_mul_of_pos_right p (in_box hr).1)
        rw [ite_eq_right (not_le.mpr big), mul_zero]
      _ = _ := by
        apply sum_congr rfl
        intro p hp
        symm
        apply sum_subset (primes_mono (a/x) h)
        intro r hr out
        have big := (primes_cut (a/x) hr out).trans_le (Nat.le_mul_of_pos_left r (in_box hp).1)
        rw [ite_eq_right (not_le.mpr big), mul_zero]

theorem sectionSum_le [LinearOrder K] [IsStrictOrderedRing K] (a : GroupAt k)
    {u v : ℕ → K} (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p) (h : X ≤ n) :
    sectionSum X a u v n ≤ sectionSum n a u v n := by
  have pos (j : ℕ) : (0:K) ≤ if j ≤ n then 1 else 0 := by split <;> norm_num
  unfold sectionSum box
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (primes_mono a h) fun p _ _ => mul_nonneg (hu p) (pos p)
  · apply sum_le_sum
    intro x _
    have good (p r : ℕ) : 0 ≤ v p * v r * if p*r ≤ n then 1 else 0 :=
      mul_nonneg (mul_nonneg (hv p) (hv r)) (pos _)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (primes_mono x h)
      (fun p _ _ => sum_nonneg fun r _ => good p r))
    apply sum_le_sum
    intro p _
    exact sum_le_sum_of_subset_of_nonneg (primes_mono (a/x) h) fun r _ _ => good p r

end Andreev.Tower
