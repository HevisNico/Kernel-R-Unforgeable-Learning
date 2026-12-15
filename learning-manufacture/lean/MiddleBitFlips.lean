module

public import MiddleBitIntervals

/-! Recover the shift up to a coarse error from the directed 0-to-1
transition rate and the half containing the shift. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

variable {n r : ℕ} {d : Word} {Y Y' q q' s s' : G n} {δ : ℚ}

def high (z : G n) : Prop := 2^n ≤ 2*z.val
def radius (s : G n) := min s.val (2^n-s.val)
def start (s : G n) := (2^n)/2 - s.val

def rises (s z : G n) := ¬ high z ∧ high (z+s)

theorem twice_half (hn : 0 < n) : 2^n = 2*((2:ℕ)^n/2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  omega

theorem rises_iff (hn : 0 < n) (s z : G n) :
    rises s z ↔ (z-(start s : G n)).val < radius s := by
  have hh := twice_half hn
  have := s.val_lt
  have := z.val_lt
  rw [interval_spec z (by unfold radius start; omega)]
  unfold rises high radius start
  by_cases h : z.val+s.val < 2^n
  · rw [ZMod.val_add_of_lt h]
    omega
  rw [ZMod.val_add_of_le (le_of_not_gt h)]
  omega

def rate (d : Word) (Y q s : G n) : ℚ :=
  𝔼 u ∈ d.powerset, flag (rises s (Y*(num u : G n) + q))

theorem rate_error (hr : r < n) (hδ : 0 ≤ δ) (hv : variance r d Y ≤ δ^2) (q s : G n) :
    |rate d Y q s - (radius s : ℚ) / 2^n| ≤ 2^r / (2:ℚ)^n + δ := by
  have he : rate d Y q s = mass d Y (q-start s) (radius s) := by
    unfold rate mass
    simp_rw [rises_iff (by omega : 0 < n),add_sub_assoc]
  rw [he]
  exact coarse hr.le hδ hv _ ((min_le_left _ _).trans s.val_lt.le)

theorem rate_eq
    (h₀ : ∀ u ∈ d.powerset, high (Y*(num u : G n)+q) ↔ high (Y'*(num u : G n)+q'))
    (h₁ : ∀ u ∈ d.powerset, high (Y*(num u : G n)+q+s) ↔ high (Y'*(num u : G n)+q'+s')) :
    rate d Y q s = rate d Y' q' s' := by
  refine expect_congr rfl fun u hu => ?_
  unfold rises
  rw [h₀ u hu,h₁ u hu]

theorem same_half (hl : high s ↔ high s') :
    |(s.val:ℚ) - s'.val| = |(radius s : ℚ) - radius s'| := by
  have := s.val_lt
  have := s'.val_lt
  unfold high at hl
  by_cases h : 2^n ≤ 2*s.val
  · rw [show radius s = 2^n-s.val by unfold radius; omega,
      show radius s' = 2^n-s'.val by unfold radius; omega,
      Nat.cast_sub s.val_lt.le,Nat.cast_sub s'.val_lt.le,
      show ((↑(2^n : ℕ) : ℚ) - s.val) - (↑(2^n : ℕ) - s'.val) =
        -((s.val : ℚ) - s'.val) by ring,abs_neg]
  rw [show radius s = s.val by unfold radius; omega,
    show radius s' = s'.val by unfold radius; omega]

/-- Comparison of the integer representatives of two shifts. -/
theorem shift_bound (hr : r < n) (hδ : 0 ≤ δ)
    (hv : variance r d Y ≤ δ^2) (hv' : variance r d Y' ≤ δ^2)
    (hl : high s ↔ high s') (he : rate d Y q s = rate d Y' q' s') :
    |(s.val : ℚ) - s'.val| ≤ 2 * (2^r + δ * 2^n) := by
  have h := abs_le.mp (rate_error hr hδ hv q s)
  have h' := abs_le.mp (rate_error hr hδ hv' q' s')
  have hp : (0:ℚ) < 2^n := by positivity
  rw [same_half hl]
  apply (div_le_div_iff_of_pos_right hp).mp
  rw [← abs_of_pos hp,← abs_div,sub_div,abs_le,abs_of_pos hp]
  rw [mul_div_assoc,add_div,mul_div_cancel_right₀ _ hp.ne']
  constructor <;> linarith

end MiddleBit
