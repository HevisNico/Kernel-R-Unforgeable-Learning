module

public import AndreevSieveBase

/-! # The short intervals of the sieve

Multiplying rough integers by the first Y positive integers bounds
their harmonic mass on a shifted interval. Averaging over the unit
classes gives a bound for one class from a discrepancy estimate at
a smaller cutoff.
-/

@[expose] public section
namespace Andreev.Tower.Sieve
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {k y z u v : ℕ}

def sparse (y u v : ℕ) := (Ioc u v).filter fun m => m.Coprime y.factorial

theorem sparse_product (u v Y : ℕ) :
    (∑ m ∈ sparse Y u v, (m : K)⁻¹) * initial K Y ≤ (∑ i ∈ Ioc u (v*Y), (i : K)⁻¹) := by
  let S := sparse Y u v ×ˢ Icc 1 Y
  let f (z : ℕ × ℕ) := z.1 * z.2
  have div {z w : ℕ × ℕ} (hz : z ∈ S) (hw : w ∈ S) (e : f z = f w) : z.1 ∣ w.1 := by
    have co := (mem_filter.mp (mem_product.mp hz).1).2
    obtain ⟨hb,lim⟩ := mem_Icc.mp (mem_product.mp hw).2
    apply (co.of_dvd_right (Nat.dvd_factorial hb lim)).dvd_of_dvd_mul_right
    change z.1 ∣ f w
    rw [← e]
    exact dvd_mul_right _ _
  have inj : Set.InjOn f ↑S := by
    intro z hz w hw e
    have eq := Nat.dvd_antisymm (div hz hw e) (div hw hz e.symm)
    have pos := (mem_Ioc.mp (mem_filter.mp (mem_product.mp hz).1).1).1
    apply Prod.ext eq
    apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt pos)
    change z.1 * z.2 = w.1 * w.2 at e
    rw [e, eq]
  have sub : S.image f ⊆ Ioc u (v*Y) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hb⟩ := mem_product.mp hz
    obtain ⟨mp,ml⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    obtain ⟨bp,bl⟩ := mem_Icc.mp hb
    exact mem_Ioc.mpr ⟨mp.trans_le (Nat.le_mul_of_pos_right _ bp), Nat.mul_le_mul ml bl⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (m:K)⁻¹)
    sub (fun m _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)))
  rw [sum_image inj]
  unfold S f initial
  rw [sum_product, sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by simp only [Nat.cast_mul, mul_inv]

theorem total_mass (k y u v : ℕ) (w : ℕ → K) (pos : ∀ i ∈ Ioc u v, 0 ≤ w i) :
    ∑ a : GroupAt k, mass y a w u v ≤ (Fintype.card (GroupAt k) : K) *
      ∑ m ∈ sparse y u v, w m := by
  unfold mass
  rw [sum_comm, mul_sum, sparse, sum_filter]
  apply sum_le_sum
  intro m hm
  by_cases ok : ∃ a : GroupAt k, keep y a m
  · obtain ⟨a,ha⟩ := ok
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · rw [term, ite_eq_left ha, ite_eq_left ha.1]
    · intro b _ ne
      exact ite_eq_right fun e => ne (Units.ext (e.2.symm.trans ha.2))
  · rw [sum_eq_zero (fun a _ => show term y a w m = 0 from
      ite_eq_right fun e => ok ⟨a,e⟩)]
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (pos m hm)
    · exact le_rfl

theorem single_mass {w : ℕ → K} {B : K}
    (h : Osc k y w B) (lo : step k ≤ u) (hi : u ≤ v)
    (pos : ∀ i ∈ Ioc u v, 0 ≤ w i) (a : GroupAt k) :
    mass y a w u v ≤ B + ∑ m ∈ sparse y u v, w m := by
  have total := total_mass k y u v w pos
  have gap := sum_le_sum (s := univ) (fun b _ => (abs_le.mp (h u v lo hi a b)).2)
  rw [sum_sub_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at gap
  have cp : 0 < (Fintype.card (GroupAt k) : K) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ cp).mp
  linarith only [gap,total]

theorem mass_pos {w : ℕ → K} (pos : ∀ i ∈ Ioc u v, 0 ≤ w i) (a : GroupAt k) :
    0 ≤ mass z a w u v := by
  apply sum_nonneg
  intro i hi
  unfold term
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (pos i hi)
  · exact le_rfl

theorem mass_le {w : ℕ → K} (le : y ≤ z) (pos : ∀ i ∈ Ioc u v, 0 ≤ w i) (a : GroupAt k) :
    mass z a w u v ≤ mass y a w u v := by
  apply sum_le_sum
  intro i hi
  unfold term
  by_cases ok : keep z a i
  · rw [ite_eq_left ok, ite_eq_left (keep_mono le ok)]
  · rw [ite_eq_right ok]
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (pos i hi)
    · exact le_rfl

end Andreev.Tower.Sieve
