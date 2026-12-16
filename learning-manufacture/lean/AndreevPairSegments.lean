module

public import AndreevPairBins
public import AndreevPairSmooth

/-! # Reduction to ordinary partial sums

For p in the window use log(p)/p. At index i the bin holds the single
term log²(p)/p for p = i+1, and all ordered pairs with product i+1.
Only an upper estimate is used past the right endpoint of the window.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset Moments

def raw (Y X p : ℕ) : ℝ := if Y < p ∧ p ≤ X then Real.log p / p else 0
def single (Y X p : ℕ) : ℝ := Real.log p * raw Y X p

variable {k Y X : ℕ}

def cumulative (Y X : ℕ) (a : GroupAt k) (n : ℕ) :=
  (Fintype.card (GroupAt k) : ℝ) * ∑ i ∈ range n, bin X a (single Y X) (raw Y X) i

def scaled (Y X : ℕ) (a : GroupAt k) (t : ℝ) (i : ℕ) :=
  (Fintype.card (GroupAt k) : ℝ) * t^2 * bin X a (single Y X) (raw Y X) i

theorem scaled_nonneg (Y X : ℕ) (a : GroupAt k) (t : ℝ) (i : ℕ) :
    0 ≤ scaled Y X a t i := by
  have pos (p : ℕ) : 0 ≤ raw Y X p := by
    unfold raw
    split
    · exact div_nonneg (log_nat p) (Nat.cast_nonneg _)
    · exact le_rfl
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (bin_nonneg X a (u := single Y X) (fun p => mul_nonneg (log_nat p) (pos p)) pos i)

theorem scaled_sum (Y X : ℕ) (a : GroupAt k) (t : ℝ) (n : ℕ) :
    ∑ i ∈ range n, scaled Y X a t i = t^2 * cumulative Y X a n := by
  unfold scaled cumulative
  rw [← mul_sum]
  ring

theorem kernel_mul (t : ℝ) (p r : ℕ) (hp : 0 < p) (hr : 0 < r) :
    kernel t (p*r) = kernel t p * kernel t r := by
  unfold kernel point
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hr.ne'),
    ← Real.exp_add, mul_add, neg_add]

theorem shift_eq (k Y X : ℕ) (s r : ℝ) (p : ℕ) :
    shifted k Y X s r p = (Fintype.card (GroupAt k) : ℝ) * s *
      (raw Y X p * kernel ((1+r)*s) p) := by
  unfold shifted first raw kernel point
  split
  next mem =>
    have hp : 0 < (p:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt mem.1
    rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_def_of_pos hp,
      show -((1+r)*s*Real.log p) = -(Real.log p * s) + -(r * (s * Real.log p)) by ring,
      Real.exp_add, Real.exp_neg (Real.log p * s)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  next => rw [zero_mul, zero_mul, mul_zero]

theorem pair_sum (Y X : ℕ) (a : GroupAt k) (s r : ℝ) :
    pairValue k Y X s r a = (Fintype.card (GroupAt k) : ℝ) *
      ∑ i ∈ range (X^2), kernel ((1+r)*s) (i+1) * scaled Y X a ((1+r)*s) i := by
  apply normalized X a (single Y X) (raw Y X) (second s (shifted k Y X s r))
    (shifted k Y X s r) (kernel ((1+r)*s)) (Fintype.card (GroupAt k) : ℝ) s r
    (kernel_mul _) (shift_eq k Y X s r)
  intro p
  rw [second, shift_eq, single]
  ring

def error (X : ℕ) : ℝ := (Real.log X)^2 / 10^45

structure Segments (k Y X : ℕ) : Prop where
  lower : ∀ a : GroupAt k, ∀ n ≤ X, (Real.log n)^2 - error X ≤ cumulative Y X a n
  upper : ∀ a : GroupAt k, ∀ n ≤ X^2, cumulative Y X a n ≤ (Real.log n)^2 + error X

variable {t : ℝ}

theorem scaled_error (hi : point t X ≤ 101) (pos : 0 < t) :
    t^2 * error X ≤ 1 / 10^40 := by
  have lo : 0 ≤ point t X := mul_nonneg pos.le (log_nat X)
  have bd := pow_le_pow_left₀ lo hi 2
  unfold point at bd
  unfold error
  linarith only [bd]

theorem Segments.upper_scaled (h : Segments k Y X) (a : GroupAt k) (pos : 0 < t)
    (hi : point t X ≤ 101) (n : ℕ) (hn : n ≤ X^2) :
    ∑ i ∈ range n, scaled Y X a t i ≤ point t n^2 + 1 / 10^40 := by
  rw [scaled_sum, point, mul_pow]
  linarith only [scaled_error hi pos, mul_le_mul_of_nonneg_left (h.upper a n hn) (sq_nonneg t)]

theorem Segments.short (h : Segments k Y X) (a : GroupAt k) (pos : 0 < t)
    (hi : point t X ≤ 101) (n : ℕ) (hn : n ≤ X) :
    |(∑ i ∈ range n, scaled Y X a t i) - point t n^2| ≤ 1 / 10^40 := by
  rw [abs_le]
  constructor
  · rw [scaled_sum, point, mul_pow]
    linarith only [scaled_error hi pos, mul_le_mul_of_nonneg_left (h.lower a n hn) (sq_nonneg t)]
  · exact sub_le_iff_le_add'.mpr
      (h.upper_scaled a pos hi n (hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) X)))

theorem Segments.smooth_bounds (h : Segments k Y X) (a : GroupAt k) (pos : 0 < t)
    (tiny : t ≤ 1/10^46) (lo : 100 ≤ point t X) (hi : point t X ≤ 101) :
    |(∑ i ∈ range (X^2), kernel t (i+1) * scaled Y X a t i) - 2| ≤ tolerance := by
  have big : point t (X^2) ≤ 202 := by
    unfold point at hi ⊢
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith only [hi]
  have firstPart := smooth pos tiny X lo (hi.trans (by norm_num)) _ (h.short a pos hi)
  have whole := (logarithmic pos).upper (X^2) big _ _ (h.upper_scaled a pos hi)
  have extend : (∑ i ∈ range X, kernel t (i+1) * scaled Y X a t i) ≤
      ∑ i ∈ range (X^2), kernel t (i+1) * scaled Y X a t i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_self_pow (by decide : 2 ≠ 0) X))
      fun i _ _ => mul_nonneg (Real.exp_pos _).le (scaled_nonneg _ _ _ _ i)
  rw [abs_le] at firstPart ⊢
  constructor
  · linarith only [firstPart.1, extend]
  · unfold tolerance
    linarith only [whole, mul_le_mul_of_nonneg_left big pos.le, tiny]

theorem Segments.formula (h : Segments k Y X) (s r : ℝ)
    (pos : 0 < (1+r)*s) (tiny : (1+r)*s ≤ 1/10^46)
    (lo : 100 ≤ point ((1+r)*s) X) (hi : point ((1+r)*s) X ≤ 101) :
    PairEstimate k Y X s r := by
  intro a
  obtain ⟨le,ge⟩ := abs_le.mp (h.smooth_bounds a pos tiny lo hi)
  rw [pair_sum, mul_comm (2 - _), mul_comm (2 + _)]
  have nonneg : 0 ≤ (Fintype.card (GroupAt k) : ℝ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [le]) nonneg,
    mul_le_mul_of_nonneg_left (by linarith only [ge]) nonneg⟩

end Andreev.Tower
end
