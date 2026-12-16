module

public import AndreevTripleWeights

/-! # A finite sieve criterion for the field bound

No varying-conductor real character estimate is needed in this criterion.
The four reduced classes modulo 12 suffice for the lower bound. The
analytic inputs are kept explicit: a total mass bound, an upper bound
per reduced class, lower bounds at fixed modulus and a three-prime
symmetry estimate.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

instance (k : ℕ) : NeZero (step k) := ⟨(Nat.zero_lt_of_lt (step_large k)).ne'⟩

abbrev GroupAt (k : ℕ) := (ZMod (step k))ˣ

variable {k : ℕ}

def residue (x : GroupAt k) := (x.val.val) % 12

theorem same_class (x y : GroupAt k) (h : residue x = residue y) :
    ∃ z : GroupAt k, x/y = z^2 := by
  have eq : x^(3^k) = y^(3^k) := by
    apply Units.ext
    have e := (ZMod.natCast_eq_natCast_iff _ _ (step k)).mpr
      (lift_congruence (a := x.val.val) (b := y.val.val) h k)
    simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val] using e
  have hd : (x/y)^(3^k) = 1 := by rw [div_pow, eq, div_self']
  obtain ⟨r, hr⟩ := (show Odd (3:ℕ) from ⟨1, rfl⟩).pow (n := k)
  refine ⟨(x/y)^(r+1), ?_⟩
  rw [← pow_mul, show (r+1)*2 = 3^k+1 by omega, pow_succ, hd, one_mul]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The upper limit of the single-prime sum is the cube of that used
for the individual factors in the three-prime sum. -/
def singles (k X : ℕ) (u : ℕ → K) :=
  ∑ p ∈ range (X^3 + 1) with p.Prime ∧ step k ∣ p-1, u p

def weights (k X : ℕ) (w : ℕ → K) (a : GroupAt k) :=
  ∑ p ∈ (range (X+1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod (step k)) = a.val), w p

/-- Sufficient inequalities for normalized prime weights. The normalization
sets the mean near 100, allowing a class bound slightly larger than
twice the mean. The single-prime weights may absorb the normalization
in the symmetry formula. -/
structure Bounds (k X : ℕ) (w u : ℕ → K) : Prop where
  positive : ∀ p, 0 ≤ w p
  total : 100 * (Fintype.card (GroupAt k) : K) ≤ ∑ a, weights k X w a
  cap : ∀ a, weights k X w a ≤ 201
  fixed : ∀ g : GroupAt k, 3 * (Fintype.card (GroupAt k) : K) ≤
    ∑ a : GroupAt k with residue a = residue g, weights k X w a
  symmetry : 40000 * Mixing.third (weights k X w) ≤
    (Fintype.card (GroupAt k) : K)^2 + singles k X u

theorem Bounds.prime {X : ℕ} {w u : ℕ → K} (h : Bounds k X w u) :
    ∃ p : ℕ, p.Prime ∧ step k ∣ p-1 ∧ p ≤ X^3 := by
  have pos (a : GroupAt k) : 0 ≤ weights k X w a := sum_nonneg fun p _ => h.positive p
  have lower := Mixing.third_lower (weights k X w) pos h.total h.cap fun g =>
    ⟨_, h.fixed g, fun a ha => same_class g a (mem_filter.mp ha).2.symm⟩
  have hit : singles k X u ≠ 0 := by
    intro he
    have e := h.symmetry
    rw [he, add_zero] at e
    linarith only [e, lower, sq_nonneg (Fintype.card (GroupAt k) : K)]
  obtain ⟨p, hp, _⟩ := exists_ne_zero_of_sum_ne_zero hit
  obtain ⟨hr, prime, div⟩ := mem_filter.mp hp
  exact ⟨p, prime, div, Nat.le_of_lt_succ (mem_range.mp hr)⟩

/-- A fixed initial segment of the tower is absorbed by going up
the same number of levels at every modulus. -/
theorem estimate_of_sieve {d j : ℕ}
    (h : ∀ k ≥ j, ∃ w u : ℕ → K, Bounds k (step k ^ d) w u) :
    Estimate ((3^j)^(d*3)) (d*3) := by
  intro k
  obtain ⟨w, u, ok⟩ := h (k+j) (Nat.le_add_left _ _)
  obtain ⟨p, hp, div, size⟩ := ok.prime
  have eq : step (k+j) = 3^j * step k := by unfold step; rw [pow_add]; ring
  rw [eq] at div size
  refine ⟨p, hp, dvd_trans (dvd_mul_left _ _) div, ?_⟩
  rwa [← mul_pow, pow_mul]

end Andreev.Tower
