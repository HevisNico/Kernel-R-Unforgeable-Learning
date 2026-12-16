module

public import AndreevPrimeTower

/-! # Real characters along the tower

Cubing lifts a congruence by one level. Consequently all multiplicative
characters with values in {0, 1, -1} have period 12, uniformly in the
height. For lower bounds on the real Fourier coefficients it therefore
suffices to count a fixed class, independently of the growing modulus.
-/

@[expose] public section
namespace Andreev.Tower

variable {a b k : ℕ}

theorem cube (h : a ≡ b [MOD step k]) : a^3 ≡ b^3 [MOD step (k+1)] := by
  have t : 3 ∣ step k := dvd_trans (by decide : 3 ∣ 12) (dvd_mul_right _ _)
  have he : a ≡ b [MOD 3] := h.of_dvd t
  have f : a^2 + a*b + b^2 ≡ 0 [MOD 3] := by
    refine ((he.pow 2).add (he.mul_right b) |>.add (Nat.ModEq.refl (b^2))).trans ?_
    rw [show b^2 + b*b + b^2 = 3*b^2 by ring]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_pow,
    show step (k+1) = step k * 3 by unfold step; ring, Nat.cast_mul,
    show (b:ℤ)^3 - a^3 = (b-a)*((a:ℤ)^2 + a*b + b^2) by ring]
  apply mul_dvd_mul h.dvd
  exact_mod_cast Nat.modEq_zero_iff_dvd.mp f

theorem lift_congruence (h : a ≡ b [MOD 12]) (k : ℕ) :
    a^(3^k) ≡ b^(3^k) [MOD step k] := by
  induction k with
  | zero => simpa [step] using h
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul]
    exact cube ih

variable {R : Type} [Monoid R] (χ : ℕ →* R)

theorem period_twelve (period : ∀ x y, x ≡ y [MOD step k] → χ x = χ y)
    (real : ∀ x, χ x ^ 3 = χ x) (h : a ≡ b [MOD 12]) : χ a = χ b := by
  have fixed (x j : ℕ) : χ (x ^ (3 ^ j)) = χ x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, map_pow, ih, real]
  simpa only [fixed] using period _ _ (lift_congruence h k)

open Finset

/-- Only the mass of 1 modulo 12 enters the lower bound. This holds
for arbitrary nonnegative weights, including those supported on primes. -/
theorem signed_lower {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ψ : ℕ →* K) (period : ∀ x y, x ≡ y [MOD step k] → ψ x = ψ y)
    (values : ∀ x, ψ x = 0 ∨ ψ x = 1 ∨ ψ x = -1)
    (s : Finset ℕ) (w : ℕ → K) (hw : ∀ n ∈ s, 0 ≤ w n) :
    2 * (∑ n ∈ s with n % 12 = 1, w n) ≤ (∑ n ∈ s, w n) + ∑ n ∈ s, w n * ψ n := by
  have real (n : ℕ) : ψ n ^ 3 = ψ n := by
    rcases values n with e | e | e <;> rw [e] <;> norm_num
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have pos := hw n hn
  split
  · next h =>
    have eq := period_twelve ψ period real (a := n) (b := 1) h
    rw [eq, map_one, mul_one, two_mul]
  · have low : -1 ≤ ψ n := by rcases values n with e | e | e <;> rw [e] <;> norm_num
    rw [mul_zero]
    have e := mul_le_mul_of_nonneg_left low pos
    rw [mul_neg_one] at e
    exact neg_le_iff_add_nonneg'.mp e

end Andreev.Tower
