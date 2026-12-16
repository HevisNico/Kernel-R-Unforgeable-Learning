module

public import AndreevNaturalPairs

/-! # Weighted discrepancies on intervals

All intervals are open on the left. Partial summation transfers a
discrepancy bound to any nonnegative decreasing multiplier.
-/

@[expose] public section
namespace Andreev.Tower.Sieve
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u v t k z : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem split_sum (f : ℕ → K) (lo : u ≤ t) (hi : t ≤ v) :
    ∑ i ∈ Ioc u v, f i = (∑ i ∈ Ioc u t, f i) + ∑ i ∈ Ioc t v, f i := by
  have eq : Ioc u v = Ioc u t ∪ Ioc t v := by
    ext x
    simp only [mem_union, mem_Ioc]
    omega
  rw [eq, sum_union]
  rw [disjoint_left]
  intro x hx hy
  exact (not_lt.mpr (mem_Ioc.mp hx).2) (mem_Ioc.mp hy).1

theorem abel_signed (f r : ℕ → K) (B : K) (le : u ≤ v)
    (bound : ∀ i ≥ u, ∑ m ∈ Ioc u i, f m ≤ B)
    (dec : ∀ i > u, r (i+1) ≤ r i) :
    ∑ m ∈ Ioc u v, r m * f m ≤ (r (u+1) - r (v+1)) * B +
      r (v+1) * ∑ m ∈ Ioc u v, f m := by
  induction v,le using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have gap := mul_le_mul_of_nonneg_left (bound (v+1) (by omega))
      (sub_nonneg.mpr (dec (v+1) (by omega)))
    rw [sum_Ioc_succ_top h] at gap
    rw [sum_Ioc_succ_top h, sum_Ioc_succ_top h]
    linarith only [ih,gap]

theorem abel_interval (f r : ℕ → K) (B R : K) (bp : 0 ≤ B) (le : u ≤ v)
    (bound : ∀ i ≥ u, |∑ m ∈ Ioc u i, f m| ≤ B)
    (pos : ∀ i > u, 0 ≤ r i) (dec : ∀ i > u, r (i+1) ≤ r i) (top : r (u+1) ≤ R) :
    |∑ m ∈ Ioc u v, r m * f m| ≤ R * B := by
  have aux (g : ℕ → K) (bd : ∀ i ≥ u, ∑ m ∈ Ioc u i, g m ≤ B) :
      ∑ m ∈ Ioc u v, r m * g m ≤ R * B := by
    have low := abel_signed g r B le bd dec
    have high := mul_le_mul_of_nonneg_left (bd v le) (pos (v+1) (by omega))
    linarith only [low,high,mul_le_mul_of_nonneg_right top bp]
  rw [abs_le]
  refine ⟨?_,aux f fun i hi => (abs_le.mp (bound i hi)).2⟩
  have rev := aux (fun i => -f i) (fun i hi => by
    rw [sum_neg_distrib]
    linarith only [(abs_le.mp (bound i hi)).1])
  simp only [mul_neg, sum_neg_distrib] at rev
  linarith only [rev]

def keep (z : ℕ) (a : GroupAt k) (m : ℕ) : Prop :=
  m.Coprime z.factorial ∧ (m : ZMod (step k)) = a.val

instance (z : ℕ) (a : GroupAt k) : DecidablePred (keep z a) := fun _ => by
  unfold keep
  infer_instance

def term (z : ℕ) (a : GroupAt k) (w : ℕ → K) (m : ℕ) :=
  if keep z a m then (Fintype.card (GroupAt k) : K) * w m else 0

def mass (z : ℕ) (a : GroupAt k) (w : ℕ → K) (u v : ℕ) :=
  ∑ m ∈ Ioc u v, term z a w m

def Osc (k z : ℕ) (w : ℕ → K) (B : K) : Prop :=
  ∀ (u v : ℕ), step k ≤ u → u ≤ v → ∀ a b : GroupAt k,
    |mass z a w u v - mass z b w u v| ≤ B

theorem weighted {w : ℕ → K} {B : K} (h : Osc k z w B) (bp : 0 ≤ B) (r : ℕ → K)
    (le : step k ≤ u) (hi : u ≤ v) (R : K)
    (pos : ∀ i > u, 0 ≤ r i) (dec : ∀ i > u, r (i+1) ≤ r i) (top : r (u+1) ≤ R)
    (a b : GroupAt k) :
    |mass z a (fun i => r i * w i) u v - mass z b (fun i => r i * w i) u v| ≤ R * B := by
  have scale (x : GroupAt k) (i : ℕ) : term z x (fun j => r j * w j) i = r i * term z x w i := by
    unfold term
    split
    · exact mul_left_comm _ _ _
    · rw [mul_zero]
  unfold mass
  simp_rw [scale, ← sum_sub_distrib, ← mul_sub]
  apply abel_interval _ _ _ _ bp hi _ pos dec top
  intro i hi'
  rw [sum_sub_distrib]
  exact h u i le hi' a b

end Andreev.Tower.Sieve
