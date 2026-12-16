module

public import AndreevPairDamping

/-! # A two-prime criterion on the tower

The three weights represent a first moment, its logarithmic derivative
and a second evaluation of the first moment. All sums stop at X. The
second evaluation only needs a one-sided estimate at residue one.
-/

@[expose] public section
namespace Andreev.Tower
open Finset Moments

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {k X : ℕ} {w u v : ℕ → K}

/-- All pointwise inequalities are on individual weights. The only
distribution estimates are for the total, the fixed modulus 12 and
the two evaluations of the pair sum. -/
structure PairTest (k X : ℕ) (w u v : ℕ → K) : Prop where
  positive : ∀ p, 0 ≤ w p
  second : ∀ p, 0 ≤ u p
  bounded : ∀ p, u p ≤ 100 * w p
  decrease : ∀ p, v p ≤ w p
  change : ∀ p, w p - v p ≤ delta * u p
  mass : ∑ x, weights k X w x ≤ (1 + tolerance) * (Fintype.card (GroupAt k) : K)
  fixed : ∀ h, ∑ x ∈ fiber (project k) h, weights k X w x ≤ 2/5 * (Fintype.card (GroupAt k) : K)
  lower : ∀ x, (2 - tolerance) * (Fintype.card (GroupAt k) : K) ≤ (Fintype.card (GroupAt k) : K) * weights k X u x +
    conv (weights k X w) (weights k X w) x
  upper : ∀ x, (Fintype.card (GroupAt k) : K) * weights k X u x +
    conv (weights k X w) (weights k X w) x ≤ (2 + tolerance) * (Fintype.card (GroupAt k) : K)
  nearby : (1 + delta)^2 * conv (weights k X v) (weights k X v) 1 ≤ (2+tolerance) * (Fintype.card (GroupAt k) : K)

theorem PairTest.original (h : PairTest k X w u v) :
    PairBounds (weights k X w) (weights k X u) := by
  refine ⟨fun _ => sum_nonneg fun p _ => h.positive p,
    fun _ => sum_nonneg fun p _ => h.second p, ?_, h.mass, h.lower, h.upper⟩
  intro x
  unfold weights
  rw [mul_sum]
  exact sum_le_sum fun p _ => h.bounded p

theorem PairTest.damped (h : PairTest k X w u v) :
    Damping (weights k X w) (weights k X u) (weights k X v) := by
  refine ⟨fun _ => sum_le_sum fun p _ => h.decrease p, ?_, h.nearby⟩
  intro x
  unfold weights
  rw [← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun p _ => h.change p

theorem PairTest.prime (h : PairTest k X w u v) :
    ∃ p : ℕ, p.Prime ∧ step k ∣ p-1 ∧ p ≤ X := by
  have sq (x y : GroupAt k) (e : project k x = project k y) : ∃ z, x/y = z^2 :=
    same_class x y (by rw [← project_val, ← project_val, e])
  have found := hit h.original h.damped (project k) small_card sq h.fixed
  obtain ⟨p,hp,_⟩ := exists_ne_zero_of_sum_ne_zero found.ne'
  obtain ⟨hr, prime, congr⟩ := mem_filter.mp hp
  have e : (1 : ℕ) ≡ p [MOD step k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_one, congr, Units.val_one]
  exact ⟨p,prime,(Nat.modEq_iff_dvd' prime.one_lt.le).mp e,Nat.le_of_lt_succ (mem_range.mp hr)⟩

theorem estimate_of_pairs {d j : ℕ}
    (h : ∀ k ≥ j, ∃ w u v : ℕ → K, PairTest k (step k ^ d) w u v) :
    Estimate ((3^j)^d) d := by
  intro k
  obtain ⟨w, u, v, ok⟩ := h (k+j) (Nat.le_add_left _ _)
  obtain ⟨p, hp, div, size⟩ := ok.prime
  have eq : step (k+j) = 3^j * step k := by unfold step; rw [pow_add]; ring
  rw [eq, mul_pow] at size
  rw [eq] at div
  exact ⟨p, hp, dvd_trans (dvd_mul_left _ _) div, size⟩

end Andreev.Tower
