module

public import AndreevTowerPairs

/-! # From a two-factor estimate to a dense second moment

Write a and b for the first two normalized moments and N for the group
order. Averaging the lower estimate for N b + a ∗ a controls the mass
of b, both globally and inside each of the four fibers. Its upper
estimate bounds every value of b.
-/

@[expose] public section
namespace Andreev.Moments
open Finset

variable {G H K : Type} [CommGroup G] [Fintype G] [CommGroup H] [Fintype H] [DecidableEq H]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

local notation "N" => (Fintype.card G : K)

def tolerance : K := 1 / 10^38

structure PairBounds (a b : G → K) : Prop where
  apos : ∀ x, 0 ≤ a x
  bpos : ∀ x, 0 ≤ b x
  dom : ∀ x, b x ≤ 100 * a x
  mass : ∑ x, a x ≤ (1 + tolerance) * N
  lower : ∀ x, (2 - tolerance) * N ≤ N * b x + conv a a x
  upper : ∀ x, N * b x + conv a a x ≤ (2 + tolerance) * N

def scale (b : G → K) (x : G) := (1001 / 10) * b x

namespace PairBounds
variable {a b : G → K} (h : PairBounds a b)
include h

theorem positive (x : G) : 0 ≤ scale b x :=
  mul_nonneg (by norm_num) (h.bpos x)

theorem cap (x : G) : scale b x ≤ 201 := by
  have pos : 0 < N := by exact_mod_cast Fintype.card_pos
  have nonneg : 0 ≤ conv a a x := sum_nonneg fun y _ => mul_nonneg (h.apos y) (h.apos _)
  have bd := (le_add_of_nonneg_right nonneg).trans (h.upper x)
  rw [mul_comm (2 + _)] at bd
  have e := (mul_le_mul_iff_right₀ pos).mp bd
  unfold scale
  unfold tolerance at e
  linarith only [e]

theorem total_scaled : 100 * N ≤ ∑ x, scale b x := by
  have pos : 0 < N := by exact_mod_cast Fintype.card_pos
  have low := sum_le_sum (s := univ) (fun x _ => h.lower x)
  rw [sum_const, nsmul_eq_mul, card_univ, sum_add_distrib, ← mul_sum, total] at low
  have bound := mul_self_le_mul_self (sum_nonneg fun x _ => h.apos x) h.mass
  unfold scale
  rw [← mul_sum]
  apply (mul_le_mul_iff_right₀ pos).mp
  unfold tolerance at low bound
  linarith only [low, bound, sq_nonneg N]

theorem fixed_scaled (r : G →* H) (four : Fintype.card H = 4)
    (spread : ∀ u, ∑ x ∈ fiber r u, a x ≤ 2/5 * N) (g : G) :
    3 * N ≤ ∑ x ∈ fiber r (r g), scale b x := by
  have pos : 0 < N := by exact_mod_cast Fintype.card_pos
  have card : N ≤ 4 * ((fiber r (r g)).card : K) := by
    exact_mod_cast four_fibers r four g
  have low := sum_le_sum (s := fiber r (r g)) (fun x _ => h.lower x)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, local_total] at low
  have high := sum_le_sum (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (spread (r g / r x)) (h.apos x))
  rw [← sum_mul] at high
  have bound := high.trans (mul_le_mul_of_nonneg_right h.mass
    (mul_nonneg (by norm_num) pos.le))
  have large := mul_le_mul_of_nonneg_right card pos.le
  unfold scale
  rw [← mul_sum]
  apply (mul_le_mul_iff_right₀ pos).mp
  unfold tolerance at low bound
  linarith only [low, bound, large, sq_nonneg N]

end PairBounds
end Andreev.Moments
