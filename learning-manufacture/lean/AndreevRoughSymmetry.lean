module

public import AndreevPairSymmetry
public import AndreevRoughMass
public import Mathlib.NumberTheory.Harmonic.Bounds
public import AndreevTowerSelberg

/-! # Sufficient estimates on integers without small prime factors

This separates the distribution of rough integers from the global main
term, and the contribution of proper prime powers. The absolute mass of the
outer weights is bounded here by multiplying harmonic sums.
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
  large : step k ≤ Y
  main : ∀ n : ℕ, |(∑ a : GroupAt k, harmonic Y n a twoFactors) - (Real.log n)^2| ≤
    C * logStep k * Real.log n
  powers : ∀ (n : ℕ) (a : GroupAt k),
    |classCount k * harmonic Y n a primesOnly - classCount k * harmonic Y n a twoFactors| ≤
      C * logStep k * Real.log n

theorem initial_real (n : ℕ) : initial ℝ n = (_root_.harmonic n : ℝ) := by
  simp only [initial, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem logStep_one (k : ℕ) : 1 ≤ logStep k := by
  have large : (12 : ℝ) ≤ step k := by
    exact_mod_cast (show 12 ≤ 12 * 3^k from Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  apply (Real.le_log_iff_exp_le (show 0 < (step k : ℝ) by linarith only [large])).mpr
  linarith only [Real.exp_one_lt_d9, large]

theorem mass_bound (large : step k ≤ Y) (n : ℕ) :
    totalVariation k n (outer Y) * logStep k ≤ 2 * (logStep k + Real.log n) := by
  have small (m : ℕ) : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
  have aux := variation_product k n large (fun m => (ArithmeticFunction.moebius m : ℝ)) small
  rw [initial_real, initial_real] at aux
  have low : logStep k ≤ (_root_.harmonic (step k) : ℝ) :=
    (Moments.log_rise (Nat.le_succ (step k))).trans (log_add_one_le_harmonic _)
  have nonneg : 0 ≤ totalVariation k n (outer Y) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have bound := (mul_le_mul_of_nonneg_left low nonneg).trans (aux.trans (harmonic_le_one_add_log _))
  have upper : Real.log ((n * step k : ℕ) : ℝ) ≤ Real.log n + logStep k := by
    rcases Nat.eq_zero_or_pos n with eq|pos
    · simp only [eq, zero_mul, Nat.cast_zero, Real.log_zero, zero_add]
      exact log_nat _
    · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr pos.ne')
        (Nat.cast_ne_zero.mpr (NeZero.ne (step k)))]
      exact le_rfl
  change totalVariation k n (outer Y) * logStep k ≤ 1 + Real.log ((n * step k : ℕ) : ℝ) at bound
  linarith only [bound, upper, logStep_one k, log_nat n]

theorem RoughBounds.mass (h : RoughBounds k Y C) (hc : 2 ≤ C) (n : ℕ) :
    totalVariation k n (outer Y) * logStep k ≤ C * (logStep k + Real.log n) :=
  (mass_bound h.large n).trans (mul_le_mul_of_nonneg_right hc (add_nonneg (log_nat _) (log_nat _)))

theorem RoughBounds.compare (h : RoughBounds k Y C) (hc : 2 ≤ C) (n : ℕ)
    (a b : GroupAt k) :
    |classCount k * harmonic Y n a twoFactors - classCount k * harmonic Y n b twoFactors| ≤
      2 * C^2 * logStep k * Real.log n := by
  have pos : 0 ≤ logStep k := log_nat _
  have cp : 0 ≤ C := by linarith only [hc]
  rw [divisor_transform, divisor_transform]
  apply le_trans _ (transfer_size cp pos (log_nat n) (h.mass hc n))
  apply transform_bound
  intro i hi x y
  exact (h.distribution i x y).trans (mul_le_mul_of_nonneg_left
    (min_le_min_left _ (Moments.log_rise hi)) (mul_nonneg cp pos))

theorem RoughBounds.formula (h : RoughBounds k Y C) (hc : 2 ≤ C)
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
  ∃ (C : ℝ) (j : ℕ), 2 ≤ C ∧ ∀ k ≥ j, ∃ Y, RoughBounds k Y C

theorem RoughEstimates.symmetry (h : RoughEstimates) : Symmetry := by
  obtain ⟨C,j,hc,bounds⟩ := h
  refine ⟨2*C^2 + 2*C,j,add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) (by linarith only [hc])),fun k hk => ?_⟩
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
