module

public import AndreevRoughPowers

/-! # A single distribution estimate for the tower

The input concerns all integers free of prime factors at most Y.
There is no prime weight in the estimate. The lower cutoff may be
chosen between the modulus and any fixed power of the modulus.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset

def Distribution : Prop :=
  ∃ (A B : ℝ) (j : ℕ), 0 ≤ A ∧ 0 ≤ B ∧ ∀ k ≥ j, ∃ Y : ℕ,
    step k ≤ Y ∧ ell Y ≤ A * logStep k ∧
    ∀ (n : ℕ) (a b : GroupAt k),
      |classCount k * logarithmicSum Y n a - classCount k * logarithmicSum Y n b| ≤
        B * (logStep k)^2

variable {k Y n : ℕ}

theorem logarithmicSum_zero (a : GroupAt k) (h : n ≤ Y) : logarithmicSum Y n a = 0 := by
  unfold logarithmicSum harmonic
  apply sum_eq_zero
  intro m hm
  obtain ⟨⟨mp,ml⟩,_⟩ := mem_progression.mp hm
  unfold coefficient
  split
  next co =>
    have eq := (Nat.coprime_self m).mp (co.of_dvd_right (Nat.dvd_factorial mp (ml.trans h)))
    simp [eq]
  next => rfl

theorem Distribution.bounds (h : Distribution) : RoughEstimates := by
  obtain ⟨A,B,j,ha,hb,H⟩ := h
  let C := B + 32*A + 256
  have high : 2 ≤ C := by unfold C; linarith only [ha,hb]
  have cp : 0 ≤ C := by linarith only [high]
  refine ⟨C,j,high,fun k hk => ?_⟩
  obtain ⟨Y,large,size,dist⟩ := H k hk
  have q : 0 ≤ logStep k := log_nat _
  refine ⟨Y,?_,large,?_,?_⟩
  · intro n a b
    by_cases small : n ≤ Y
    · rw [logarithmicSum_zero a small, logarithmicSum_zero b small, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg cp q) (le_min q (log_nat _))
    · have le : logStep k ≤ Real.log n := ell_inc (large.trans (le_of_not_ge small))
      rw [min_eq_left le, mul_assoc, ← sq]
      exact (dist n a b).trans (mul_le_mul_of_nonneg_right
        (by unfold C; linarith only [ha]) (sq_nonneg _))
  · intro n
    exact (global_estimate large size n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith only [hb]) q) (log_nat _))
  · intro n a
    exact (power_estimate large size a n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith only [ha,hb]) q) (log_nat _))

theorem Distribution.estimate (h : Distribution) : ∃ c L, Estimate c L :=
  h.bounds.estimate

theorem Distribution.programs (h : Distribution) :
    BitProgram.Fast BitProgram.Forward.reduce ∧
      ∀ a b, BitProgram.Fast (BitProgram.Pad.reduce a b) :=
  h.bounds.programs

end Andreev.Tower
end
