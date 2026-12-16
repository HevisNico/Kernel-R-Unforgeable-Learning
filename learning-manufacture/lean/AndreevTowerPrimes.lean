module

public import AndreevPairTriangle
public import AndreevTowerDivisors
public import Mathlib.Data.Nat.Prime.Factorial

/-! # Extracting the prime terms of the harmonic sum

The term at a prime and those at products of two primes give the
ordinary hyperbolic sum. The cutoff on the least prime divisor is
implemented by coprimality with a factorial.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

variable {K : Type} [Field K] {k : ℕ}

def primePart (L : ℕ → K) (p : ℕ) := if p.Prime then L p else 0
def window (Y X : ℕ) (L : ℕ → K) (p : ℕ) := if Y < p ∧ p ≤ X then L p / p else 0

theorem restrict_primes (Y X : ℕ) (a : GroupAt k) (L g : ℕ → K) :
    ∑ p ∈ progression X a, coefficient Y (primePart L) p * g p =
      ∑ p ∈ primesIn X a, window Y X L p * g p := by
  have eq : primesIn X a = (progression X a).filter Nat.Prime := by
    ext p
    rw [primesIn, mem_filter, mem_range, Nat.lt_succ_iff, mem_filter, mem_progression]
    exact ⟨fun h => ⟨⟨⟨h.2.1.pos,h.1⟩,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1.2,h.2,h.1.2⟩⟩
  rw [eq, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases prime : p.Prime
  · simp [coefficient, primePart, window, prime, prime.coprime_iff_not_dvd,
      prime.dvd_factorial, (mem_progression.mp hp).1.2]
  · simp [coefficient, primePart, prime]

theorem harmonic_prime (Y X : ℕ) (a : GroupAt k) (L : ℕ → K) :
    harmonic Y X a (primePart L) = ∑ p ∈ primesIn X a, window Y X L p := by
  simpa only [mul_one, harmonic] using restrict_primes Y X a L (fun _ => 1)

theorem inner_cut (Y X : ℕ) (a : GroupAt k) (L : ℕ → K) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ primesIn (X/p) a, window Y (X/p) L r =
      ∑ r ∈ primesIn X a, window Y X L r * if p*r ≤ X then 1 else 0 := by
  have sub := primes_mono a (Nat.div_le_self X p)
  calc
    _ = ∑ r ∈ primesIn (X/p) a, window Y X L r * if p*r ≤ X then 1 else 0 := by
      apply sum_congr rfl
      intro r hr
      have le := (in_box hr).2
      have big := (in_box (sub hr)).2
      have prod : p*r ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp le
      simp [window, le, big, prod]
    _ = _ := by
      apply sum_subset sub
      intro r hr out
      have high := primes_cut a hr out
      have bad : ¬p*r ≤ X := by
        rw [mul_comm, ← Nat.le_div_iff_mul_le hp]
        exact not_le.mpr high
      rw [ite_eq_right bad, mul_zero]

def primeTerms (L : ℕ → K) (n : ℕ) :=
  primePart (fun p => L p * L p) n +
    ∑ z ∈ n.divisorsAntidiagonal, primePart L z.1 * primePart L z.2

theorem harmonic_add (Y X : ℕ) (a : GroupAt k) (f g : ℕ → K) :
    harmonic Y X a (fun n => f n + g n) = harmonic Y X a f + harmonic Y X a g := by
  unfold harmonic
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  unfold coefficient
  dsimp only
  split
  · exact add_div _ _ _
  · rw [zero_add]

theorem prime_terms_eq (Y X : ℕ) (a : GroupAt k) (L : ℕ → K) :
    harmonic Y X a (primeTerms L) =
      sectionSum X a (fun p => L p * window Y X L p) (window Y X L) X := by
  unfold primeTerms
  rw [harmonic_add, harmonic_prime, harmonic_conv]
  unfold sectionSum box
  dsimp only
  congr 1
  · apply sum_congr rfl
    intro p hp
    rw [ite_eq_left (in_box hp).2, mul_one]
    unfold window
    split
    · ring
    · rw [mul_zero]
  · apply sum_congr rfl
    intro x _
    rw [restrict_primes]
    apply sum_congr rfl
    intro p hp
    rw [harmonic_prime, inner_cut _ _ _ _ (in_box hp).1, mul_sum]
    exact sum_congr rfl fun r _ => by rw [mul_assoc]

end Andreev.Tower
