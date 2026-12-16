module

public import AndreevPairSymmetry
public import AndreevRoughTransfer
public import AndreevTowerSelberg

/-! # Sufficient estimates on integers without small prime factors

This separates the distribution of rough integers from the global main
term, the absolute mass of the outer weights and the contribution of
proper prime powers. None of the four estimates assumes a prime in the
target class.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset

def classCount (k : ℕ) := (Fintype.card (GroupAt k) : ℝ)
def logStep (k : ℕ) := Real.log (step k)
def outer (Y : ℕ) := coefficient Y (fun m => (ArithmeticFunction.moebius m : ℝ))
def primesOnly := primeTerms (fun p => Real.log p)

variable {k Y n : ℕ} {C : ℝ}

theorem prime_identity (Y : ℕ) (a : GroupAt k) (n : ℕ) :
    Q Y a n = classCount k * harmonic Y n a primesOnly := by
  rw [primesOnly, prime_terms_eq, Q, cumulative, sectionSum_eq]
  rfl

theorem divisor_transform (Y : ℕ) (a : GroupAt k) (n : ℕ) :
    harmonic Y n a twoFactors = transform n (outer Y) (logarithmicSum Y) a :=
  rough_identity Y n a

/-- All estimates have a common constant, independent of the level.
For very short segments the minimum keeps the variation bound useful. -/
structure RoughBounds (k Y : ℕ) (C : ℝ) : Prop where
  distribution : ∀ (n : ℕ) (a b : GroupAt k),
    |classCount k * logarithmicSum Y n a - classCount k * logarithmicSum Y n b| ≤
      C * logStep k * min (logStep k) (Real.log n)
  mass : ∀ n : ℕ, totalVariation k n (outer Y) * logStep k ≤ C * (logStep k + Real.log n)
  main : ∀ n : ℕ, |(∑ a : GroupAt k, harmonic Y n a twoFactors) - (Real.log n)^2| ≤
    C * logStep k * Real.log n
  powers : ∀ (n : ℕ) (a : GroupAt k),
    |classCount k * harmonic Y n a primesOnly - classCount k * harmonic Y n a twoFactors| ≤
      C * logStep k * Real.log n

theorem RoughBounds.compare (h : RoughBounds k Y C) (hc : 0 ≤ C) (n : ℕ)
    (a b : GroupAt k) :
    |classCount k * harmonic Y n a twoFactors - classCount k * harmonic Y n b twoFactors| ≤
      2 * C^2 * logStep k * Real.log n := by
  have pos : 0 ≤ logStep k := log_nat _
  rw [divisor_transform, divisor_transform]
  apply le_trans _ (transfer_size hc pos (log_nat n) (h.mass n))
  apply transform_bound
  intro i hi x y
  exact (h.distribution i x y).trans (mul_le_mul_of_nonneg_left
    (min_le_min_left _ (Moments.log_rise hi)) (mul_nonneg hc pos))

theorem RoughBounds.formula (h : RoughBounds k Y C) (hc : 0 ≤ C)
    (a : GroupAt k) (n : ℕ) :
    |Q Y a n - (Real.log n)^2| ≤ (2*C^2 + 2*C) * logStep k * Real.log n := by
  have mid := mean_bound (fun b : GroupAt k => harmonic Y n b twoFactors) _
    (h.compare hc n) a
  obtain ⟨g₁,g₂⟩ := abs_le.mp (h.main n)
  obtain ⟨p₁,p₂⟩ := abs_le.mp (h.powers n a)
  obtain ⟨m₁,m₂⟩ := abs_le.mp mid
  rw [prime_identity, abs_le]
  unfold classCount at p₁ p₂ ⊢
  constructor <;> linarith only [g₁,g₂,p₁,p₂,m₁,m₂]

def RoughEstimates : Prop :=
  ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ k ≥ j, ∃ Y, RoughBounds k Y C

theorem RoughEstimates.symmetry (h : RoughEstimates) : Symmetry := by
  obtain ⟨C,j,hc,bounds⟩ := h
  refine ⟨2*C^2 + 2*C,j,add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) hc),fun k hk => ?_⟩
  obtain ⟨Y,good⟩ := bounds k hk
  exact ⟨Y,good.formula hc⟩

theorem RoughEstimates.estimate (h : RoughEstimates) : ∃ c L, Estimate c L :=
  h.symmetry.estimate

theorem RoughEstimates.programs (h : RoughEstimates) :
    BitProgram.Fast BitProgram.Forward.reduce ∧
      ∀ a b, BitProgram.Fast (BitProgram.Pad.reduce a b) :=
  h.symmetry.programs

end Andreev.Tower
end
