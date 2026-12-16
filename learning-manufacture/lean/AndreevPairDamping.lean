module

public import AndreevPairMixing

/-! # Two nearby pair estimates force a hit

A second value of the smoothing parameter suffices. The drop of the
first moment at a group element must lie between zero and the parameter
increment times its second moment. Only the identity class is needed at
the new parameter.
-/

@[expose] public section
namespace Andreev.Moments
open Finset

variable {G H K : Type} [CommGroup G] [Fintype G] [CommGroup H] [Fintype H] [DecidableEq H]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

local notation "N" => (Fintype.card G : K)

def delta : K := 1 / 10^19

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem conv_swap (a b : G → K) : conv b a 1 = conv a b 1 := by
  unfold conv
  rw [← Equiv.sum_comp (Equiv.inv G) (fun x => a x * b (1/x))]
  simp only [Equiv.inv_apply, one_div, inv_inv]
  exact sum_congr rfl fun x _ => mul_comm _ _

structure Damping (a b c : G → K) : Prop where
  le : ∀ x, c x ≤ a x
  drop : ∀ x, a x - c x ≤ delta * b x
  upper : (1 + delta)^2 * conv c c 1 ≤ (2+tolerance) * N

variable {a b c : G → K} (h : PairBounds a b) (d : Damping a b c)
include h d

theorem difference : conv a a 1 - conv c c 1 ≤ delta * (2 * conv a b 1) := by
  rw [two_mul]
  conv_rhs => rhs; lhs; rw [← conv_swap]
  unfold conv
  rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  have e := mul_le_mul_of_nonneg_right (d.drop x) (h.apos (1/x))
  have f := mul_le_mul_of_nonneg_left (d.drop (1/x)) (h.apos x)
  have g := mul_nonneg (sub_nonneg.mpr (d.le x)) (sub_nonneg.mpr (d.le (1/x)))
  linarith only [e, f, g]

theorem hit (r : G →* H) (four : Fintype.card H = 4)
    (square : ∀ x y, r x = r y → ∃ z, x/y = z^2)
    (spread : ∀ u, ∑ x ∈ fiber r u, a x ≤ 2/5 * N) :
    0 < b 1 := by
  have pos : 0 < N := by exact_mod_cast Fintype.card_pos
  have sm := (difference h d).trans_lt (mul_lt_mul_of_pos_left (h.gap r four square spread)
    (by unfold delta; norm_num))
  have big := h.lower 1
  have upper := d.upper
  unfold delta at sm upper
  unfold tolerance at big upper
  apply lt_of_not_ge
  intro le
  have z := mul_nonpos_of_nonneg_of_nonpos pos.le le
  linarith only [sm, big, upper, z, pos]

end Andreev.Moments
