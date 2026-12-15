module

public import ExposureIndependent

/-! Count labelled suffix tests in the independent table experiment. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {Y J O : Type} [Fintype Y] [Nonempty Y] {ν t a : ℝ} {e k : ℕ}

theorem independent [Fintype J] [DecidableEq J] [Fintype O]
    (hj : Fintype.card J = k+e) {u : O → Y → ℝ} (h : Centered u ν)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (a : ℝ) :
    prob (exceptional (J := J) e u a) ≤ risk (2^e) (2^(k+e)) k (Fintype.card O) ν t a := by
  let B := family O (univ : Finset J) e
  have hc : B.card ≤ (Fintype.card O * (k+2))^(2^e) :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < k+e+2)).trans
      (labelled_count (by rwa [card_univ]))
  have hu := family_tail h ht ht' a B
  rw [show Fintype.card (Bits J) = 2^(k+e) by simp [Bits,hj]] at hu
  unfold risk
  refine le_trans ?_ (hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)))
  apply le_of_eq
  unfold exceptional B
  congr 1
  exact Subsingleton.elim _ _

end Exposure
