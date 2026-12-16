module

public import ArithTraceCubes
public import ArithEpochInverse

/-! The same panel scale absorbs the larger constant in the
elementary cancellation estimate for any positive epoch count. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
open Epochs ProbeBounds
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Fintype E] [Algebra F E]
  {e b k m : ℕ}

theorem inverse_cubes {χ : Mask E} (hχ : χ ≠ 0)
    (hc : Fintype.card E = 2^Fintype.card I) (he : 0 < e) (hb : 0 < b)
    (hs : 2^shift (4*e) k*b ≤ Fintype.card I) (hm : m = Fintype.card I/2^(k+1)) :
    SmallCubes I e m b (fun x => sign (χ x⁻¹)) := by
  obtain ⟨hl,hu,hr,hp,_⟩ := Epochs.lengths (by positivity) hb hs hm
  have hn := panels hp
  have : Nonempty (Panel I b) := Fintype.card_pos_iff.mp
    (by exact_mod_cast (show (0:ℝ) < Fintype.card (Panel I b) from lt_of_lt_of_le (by positivity) hn))
  intro u h
  have hh := cancels (Axes e) hχ
  rw [axes_card,hc] at hh
  have hd := hh.average (beta_pos (by positivity) (by positivity)) u h
  rw [axes_card] at hd
  refine hd.trans (pay hb hl hu hr ?_ (fraction hp ?_))
  · have hm' : 3*(64*2^(4*e)) ≤ 2^(4*e+8) := by rw [pow_add,mul_comm _ (2^8)]; omega
    have ha : 2*(margin (4*e) k*b+(4*e+8)) ≤ Fintype.card I := by
      have hh := (gaps (k := k) (show 0 < 4*e by omega)).2
      have hj : margin (4*e) k + (4*e+8) ≤ 2^(shift (4*e) k - 1) := by
        refine le_trans ?_ (square_le_power (by omega))
        have hx := Nat.sub_add_cancel (by omega : 1 ≤ shift (4*e) k)
        generalize shift (4*e) k - 1 = u at *
        nlinarith
      have hc := Nat.mul_le_mul_right b hj
      have := Nat.le_mul_of_pos_right (4*e+8) hb
      rw [show shift (4*e) k = shift (4*e) k - 1 + 1 by omega,pow_succ,mul_right_comm] at hs
      rw [add_mul] at hc
      omega
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (beta_bound hm' ha).trans (one_le_pow₀ (by norm_num))
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

end BinarySum

end Arithmetic
