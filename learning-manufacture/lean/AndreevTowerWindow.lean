module

public import AndreevFixedSeries

/-! # The smoothed two-prime sum

The first weight at shift r is the logarithmic prime weight divided
by p to the power 1 + (1+r)s, multiplied by the group order and s.
Both evaluations use the same interval. Only the two-prime estimate
at growing modulus remains as an input to the tower bound.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset Moments

def first (k Y X : ℕ) (s : ℝ) (p : ℕ) : ℝ :=
  if Y < p ∧ p ≤ X then
    (Fintype.card (GroupAt k) : ℝ) * s * (Real.log p / (p : ℝ) ^ (1+s))
  else 0

def shifted (k Y X : ℕ) (s r : ℝ) (p : ℕ) : ℝ :=
  first k Y X s p * Real.exp (-(r * (s * Real.log p)))

def second (s : ℝ) (w : ℕ → ℝ) (p : ℕ) := s * Real.log p * w p

def pairValue (k Y X : ℕ) (s r : ℝ) (a : GroupAt k) :=
  let w := shifted k Y X s r
  let f := weights k X w
  (1+r)^2 * ((Fintype.card (GroupAt k) : ℝ) * weights k X (second s w) a + conv f f a)

def PairEstimate (k Y X : ℕ) (s r : ℝ) : Prop :=
  ∀ a, (2-tolerance) * (Fintype.card (GroupAt k) : ℝ) ≤ pairValue k Y X s r a ∧
    pairValue k Y X s r a ≤ (2+tolerance) * (Fintype.card (GroupAt k) : ℝ)

variable {s : ℝ} {k Y X : ℕ}

theorem log_nat (p : ℕ) : 0 ≤ Real.log p := by
  rcases Nat.eq_zero_or_pos p with he | hp
  · rw [he, Nat.cast_zero, Real.log_zero]
  · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from hp) : (1:ℝ) ≤ p)

theorem base_nonneg (k p : ℕ) (hs : 0 < s) :
    0 ≤ (Fintype.card (GroupAt k) : ℝ) * s * (Real.log p / (p : ℝ) ^ (1+s)) :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.le)
    (div_nonneg (log_nat p) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem first_nonneg (k Y X : ℕ) (hs : 0 < s) (p : ℕ) : 0 ≤ first k Y X s p := by
  unfold first
  split
  · exact base_nonneg k p hs
  · exact le_rfl

theorem second_nonneg (hs : 0 < s) {w : ℕ → ℝ} (pos : ∀ p, 0 ≤ w p) (p : ℕ) :
    0 ≤ second s w p := mul_nonneg (mul_nonneg hs.le (log_nat p)) (pos p)

theorem second_bound (k Y : ℕ) (hs : 0 < s) (lim : s * Real.log X ≤ 100) (p : ℕ) :
    second s (first k Y X s) p ≤ 100 * first k Y X s p := by
  by_cases mem : Y < p ∧ p ≤ X
  · have le : Real.log p ≤ Real.log X := Real.log_le_log
      (by exact_mod_cast (Nat.zero_lt_of_lt mem.1)) (by exact_mod_cast mem.2)
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left le hs.le).trans lim)
      (first_nonneg k Y X hs p)
  · rw [second, first, ite_eq_right mem, mul_zero, mul_zero]

theorem shifts (k Y X : ℕ) (hs : 0 < s) (p : ℕ) :
    shifted k Y X s delta p ≤ first k Y X s p ∧
    first k Y X s p - shifted k Y X s delta p ≤ delta * second s (first k Y X s) p := by
  have pos := first_nonneg k Y X hs p
  have lo : 0 ≤ delta * (s * Real.log p) :=
    mul_nonneg (by unfold delta; norm_num) (mul_nonneg hs.le (log_nat p))
  constructor
  · exact mul_le_of_le_one_right pos (Real.exp_le_one_iff.mpr (neg_nonpos.mpr lo))
  · have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-(delta * (s * Real.log p)))) pos
    unfold shifted second
    linarith only [h]

theorem shifted_zero (k Y X : ℕ) (s : ℝ) : shifted k Y X s 0 = first k Y X s := by
  funext p
  simp [shifted]

theorem pair_test (hs : 0 < s) (lim : s * Real.log X ≤ 100)
    (small : ∀ h : Small, s * (∑' n, seriesTerm h s n) ≤ (1+tolerance)/4)
    (original : PairEstimate k Y X s 0) (nearby : PairEstimate k Y X s delta) :
    PairTest k X (first k Y X s) (second s (first k Y X s)) (shifted k Y X s delta) := by
  have fixed := fixed_series k X (first k Y X s) hs (fun p _ => by
    unfold first
    split
    · exact le_rfl
    · exact base_nonneg k p hs) small
  have h := first_nonneg k Y X hs
  unfold PairEstimate pairValue at original
  simp only [shifted_zero, add_zero, one_pow, one_mul] at original
  refine ⟨h, second_nonneg hs h, second_bound k Y hs lim,
    fun p => (shifts k Y X hs p).1, fun p => (shifts k Y X hs p).2,
    mass_of_fibers k X _ fixed, fixed_of_fibers k X _ fixed,
    fun a => (original a).1, fun a => (original a).2, ?_⟩
  apply le_trans _ (nearby 1).2
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_add_of_nonneg_left
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro p _
  exact second_nonneg (w := shifted k Y X s delta) hs (fun n => mul_nonneg (h n) (Real.exp_pos _).le) p

/-- Only the weighted two-prime formula at two fixed shifts is required.
The lower endpoint can depend on the modulus. -/
def UniformPairs : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d j : ℕ, ∀ k ≥ j, ∃ (Y : ℕ) (s : ℝ), 0 < s ∧ s ≤ η ∧
    s * Real.log (step k ^ d : ℕ) ≤ 100 ∧
    PairEstimate k Y (step k ^ d) s 0 ∧ PairEstimate k Y (step k ^ d) s delta

theorem UniformPairs.estimate (h : UniformPairs) : ∃ c L, Estimate c L := by
  obtain ⟨η, pos, ok⟩ := small_parameter
  obtain ⟨d, j, input⟩ := h η pos
  refine ⟨_, _, estimate_of_pairs (K := ℝ) (j := j) (d := d) ?_⟩
  intro k hk
  obtain ⟨Y, s, hs, small, lim, lo, hi⟩ := input k hk
  exact ⟨_, _, _, pair_test hs lim (ok s hs small) lo hi⟩

end Andreev.Tower
end
