module

public import AndreevPairTower
public import AndreevPairTriangle

/-! # The uniform two-prime symmetry formula suffices

The quantity Q is the progression sum multiplied by the number of
reduced residues. Its terms are log²(p)/p for single primes p ≤ n
and log(p) log(r)/(pr) for ordered pairs pr ≤ n, all primes above Y.
One constant independent of k, n and the reduced residue suffices.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Moments

variable {k Y X n : ℕ}

def Q (Y : ℕ) (a : GroupAt k) (n : ℕ) := cumulative Y n a n

theorem raw_agree (Y : ℕ) (le : X ≤ n) (p : ℕ) (hp : p ≤ X) :
    raw Y X p = raw Y n p := by
  simp [raw, hp, hp.trans le]

theorem cut_agree (Y : ℕ) (a : GroupAt k) (le : X ≤ n) (m : ℕ) :
    sectionSum X a (single Y X) (raw Y X) m =
    sectionSum X a (single Y n) (raw Y n) m := by
  refine sectionSum_congr a ?_ (raw_agree Y le) m
  intro p hp
  rw [single, single, raw_agree Y le p hp]

theorem cumulative_eq (Y : ℕ) (a : GroupAt k) (le : n ≤ X) :
    cumulative Y X a n = Q Y a n := by
  unfold Q cumulative
  rw [sectionSum_eq, sectionSum_eq, sectionSum_shrink a _ _ le, cut_agree Y a le]

theorem cumulative_le (Y X : ℕ) (a : GroupAt k) (n : ℕ) :
    cumulative Y X a n ≤ Q Y a n := by
  rcases le_total n X with le|le
  · exact (cumulative_eq Y a le).le
  have pos (p : ℕ) : 0 ≤ raw Y n p := by
    unfold raw
    split
    · exact div_nonneg (log_nat p) (Nat.cast_nonneg _)
    · exact le_rfl
  unfold Q cumulative
  rw [sectionSum_eq, sectionSum_eq, cut_agree Y a le]
  exact mul_le_mul_of_nonneg_left (sectionSum_le a (u := single Y n)
    (fun p => mul_nonneg (log_nat p) (pos p)) pos le) (Nat.cast_nonneg _)

/-- The remaining uniform analytic input. The subtraction in the
absolute value uses the same normalization for every tower level. -/
def Symmetry : Prop :=
  ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ k ≥ j, ∃ Y : ℕ, ∀ (a : GroupAt k) (n : ℕ),
    |Q Y a n - (Real.log n)^2| ≤ C * Real.log (step k) * Real.log n

theorem symmetry_error {C : ℝ} {d : ℕ} (pos : 0 ≤ C)
    (large : 2 * C * 10^45 ≤ (d:ℝ)) (le : n ≤ (step k ^ d)^2) :
    C * Real.log (step k) * Real.log n ≤ error (step k ^ d) := by
  have top := log_rise le
  change Real.log n ≤ Real.log (((step k ^ d)^2 : ℕ) : ℝ) at top
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at top
  push_cast at top
  have high := mul_le_mul_of_nonneg_left top (mul_nonneg pos (log_nat (step k)))
  have cap := mul_le_mul_of_nonneg_right large
    (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg (Real.log (step k))))
  rw [error, Nat.cast_pow, Real.log_pow]
  linarith only [high, cap]

theorem Symmetry.segments (h : Symmetry) : UniformSegments := by
  obtain ⟨C,j,hC,formula⟩ := h
  obtain ⟨d,hd⟩ := exists_nat_gt (2 * C * 10^45)
  have dp : 0 < d := by
    have e : (0:ℝ) < d := lt_of_le_of_lt (mul_nonneg
      (mul_nonneg (by norm_num) hC) (by norm_num)) hd
    exact_mod_cast e
  refine ⟨d,j,dp,fun k hk => ?_⟩
  obtain ⟨Y,good⟩ := formula k hk
  have bound (a : GroupAt k) (n : ℕ) (le : n ≤ (step k ^ d)^2) :=
    abs_le.mp ((good a n).trans (symmetry_error hC hd.le le))
  refine ⟨Y, ?_, ?_⟩
  · intro a n le
    rw [cumulative_eq Y a le]
    linarith only [(bound a n (le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))).1]
  · intro a n le
    exact (cumulative_le Y _ a n).trans (sub_le_iff_le_add'.mp (bound a n le).2)

theorem Symmetry.estimate (h : Symmetry) : ∃ c L, Estimate c L :=
  h.segments.estimate

theorem Symmetry.programs (h : Symmetry) :
    BitProgram.Fast BitProgram.Forward.reduce ∧
      ∀ a b, BitProgram.Fast (BitProgram.Pad.reduce a b) :=
  h.segments.programs

end Andreev.Tower
end
