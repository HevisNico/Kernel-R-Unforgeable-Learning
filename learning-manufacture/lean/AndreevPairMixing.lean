module

public import AndreevPairBounds

/-! # Elimination of the third convolution

The pair estimate yields a positive lower bound for the third convolution.
Summing the same estimate against the first moment gives an upper bound
if the mixed pair sum at the identity is large. The constants are separated
so that this argument needs no asymptotic notation.
-/

@[expose] public section
namespace Andreev.Moments.PairBounds
open Finset

variable {G H K : Type} [CommGroup G] [Fintype G] [CommGroup H] [Fintype H] [DecidableEq H]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

local notation "N" => (Fintype.card G : K)

variable {a b : G → K} (h : PairBounds a b)
include h

theorem compare_third :
    Mixing.third (scale b) ≤ 10010^3 * Mixing.third a := by
  have cmp (x : G) : scale b x ≤ 10010 * a x := by
    unfold scale
    linarith only [h.dom x]
  unfold Mixing.third
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  have aux := mul_le_mul (cmp x) (cmp y) (h.positive y) (mul_nonneg (by norm_num) (h.apos x))
  apply (mul_le_mul aux (cmp (x*y)⁻¹) (h.positive _)
    (le_trans (mul_nonneg (h.positive x) (h.positive y)) aux)).trans
  exact le_of_eq (by ring)

theorem lower_third (r : G →* H) (four : Fintype.card H = 4)
    (square : ∀ x y, r x = r y → ∃ z, x/y = z^2)
    (spread : ∀ u, ∑ x ∈ fiber r u, a x ≤ 2/5 * N) :
    N^2 < 20000 * (10010^3 * Mixing.third a) := by
  classical
  have lower := Mixing.third_lower (scale b) h.positive h.total_scaled h.cap
    fun g => ⟨_, h.fixed_scaled r four spread g,
      fun x hx => square g x ((mem_fiber _ _ _).mp hx).symm⟩
  exact lower.trans_le (mul_le_mul_of_nonneg_left h.compare_third (by norm_num))

theorem upper_third :
    N * conv a b 1 + Mixing.third a ≤ (2+tolerance) * N * ((1+tolerance) * N) := by
  have pos : 0 < N := by exact_mod_cast Fintype.card_pos
  calc
    _ = ∑ x, a x * (N * b (1/x) + conv a a (1/x)) := by
      rw [← conv_third, conv, conv, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, a x * ((2+tolerance) * N) := by
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h.upper (1/x)) (h.apos x)
    _ ≤ _ := by
      rw [← sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left h.mass
        (mul_nonneg (by unfold tolerance; norm_num) pos.le)

theorem gap (r : G →* H) (four : Fintype.card H = 4)
    (square : ∀ x y, r x = r y → ∃ z, x/y = z^2)
    (spread : ∀ u, ∑ x ∈ fiber r u, a x ≤ 2/5 * N) :
    2 * conv a b 1 < (4 - 1 / 10^18) * N := by
  have pos : 0 < N := by exact_mod_cast Fintype.card_pos
  have low := h.lower_third r four square spread
  have high := h.upper_third
  by_contra! contra
  have bd := mul_le_mul_of_nonneg_left contra pos.le
  unfold tolerance at high
  linarith only [low, high, bd, sq_nonneg N]

end Andreev.Moments.PairBounds
