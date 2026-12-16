module

public import AndreevPairSegments
public import AndreevBitComplexity

/-! # From uniform initial segments to the two program bounds

The exponent d is fixed before the tower level k is chosen. A single
relative precision suffices for the error measured against log² X.
The smoothing parameter 100 / log X then works at all large levels.
-/

@[expose] public section
namespace Andreev.Tower
open Moments

/-- An arithmetic statement with no smoothing parameters. -/
def UniformSegments : Prop :=
  ∃ d j : ℕ, 0 < d ∧ ∀ k ≥ j, ∃ Y, Segments k Y (step k ^ d)

theorem eventually_large (d : ℕ) (hd : 0 < d) (B : ℝ) :
    ∃ j : ℕ, ∀ k ≥ j, B ≤ Real.log (step k ^ d : ℕ) := by
  have pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (B / Real.log 3)
  refine ⟨j, fun k hk => ?_⟩
  have le : 3^k ≤ step k ^ d := by
    refine le_trans ?_ (Nat.le_self_pow hd.ne' (step k))
    unfold step
    exact Nat.le_mul_of_pos_left _ (by decide)
  have bd : B / Real.log 3 ≤ k := hj.le.trans (by exact_mod_cast hk)
  have lower := (div_le_iff₀ pos).mp bd
  apply le_trans _ (log_rise le)
  change B ≤ Real.log ((3^k : ℕ) : ℝ)
  rw [Nat.cast_pow, Real.log_pow]
  simpa using lower

theorem Segments.both {k Y X : ℕ} (h : Segments k Y X) {s : ℝ} (pos : 0 < s)
    (tiny : s ≤ 1 / 10^47) (eq : s * Real.log X = 100) :
    PairEstimate k Y X s 0 ∧ PairEstimate k Y X s delta := by
  have shift : point ((1 + delta)*s) X = (1 + delta) * (100:ℝ) := by
    rw [point, mul_assoc, eq]
  have zero : point ((1 + 0)*s) X = 100 := by rw [point, add_zero, one_mul, eq]
  constructor
  · apply h.formula
    · simpa using pos
    · linarith only [tiny]
    · exact zero.ge
    · linarith only [zero]
  · apply h.formula
    · exact mul_pos (by unfold delta; norm_num) pos
    · unfold delta
      linarith only [tiny]
    · rw [shift]
      unfold delta
      norm_num
    · rw [shift]
      unfold delta
      norm_num

theorem UniformSegments.pairs (h : UniformSegments) : UniformPairs := by
  obtain ⟨d,j,hd,H⟩ := h
  intro η ηpos
  let t := min η (1 / 10^47)
  have tp : 0 < t := lt_min ηpos (by norm_num)
  obtain ⟨m,hm⟩ := eventually_large d hd (100/t)
  refine ⟨d, max j m, fun k hk => ?_⟩
  obtain ⟨Y, bound⟩ := H k (le_trans (le_max_left _ _) hk)
  let x := Real.log (step k ^ d : ℕ)
  have high : 100/t ≤ x := hm k (le_trans (le_max_right _ _) hk)
  have xp : 0 < x := lt_of_lt_of_le (div_pos (by norm_num) tp) high
  have tiny : 100/x ≤ t := (div_le_iff₀ xp).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ tp).mp high)
  have pos : 0 < 100/x := div_pos (by norm_num) xp
  have eq := div_mul_cancel₀ 100 xp.ne'
  exact ⟨Y,100/x,pos,tiny.trans (min_le_left _ _),eq.le,
    bound.both pos (tiny.trans (min_le_right _ _)) eq⟩

theorem UniformSegments.estimate (h : UniformSegments) : ∃ c L, Estimate c L :=
  h.pairs.estimate

theorem UniformSegments.programs (h : UniformSegments) :
    BitProgram.Fast BitProgram.Forward.reduce ∧
      ∀ a b, BitProgram.Fast (BitProgram.Pad.reduce a b) := by
  obtain ⟨_,_,bound⟩ := h.estimate
  exact BitProgram.both bound

end Andreev.Tower
