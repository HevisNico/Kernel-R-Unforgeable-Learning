module

public import AndreevTowerPairs

/-! # Finite partial summation for the pair estimate

Control of cumulative sums transfers to decreasing weights with no
growth in the error. For logarithmic abscissae a difference of two
successive values of 2(1+x) exp(-x) supplies the main term.
-/

@[expose] public section
namespace Andreev.Moments
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem abel_bound (f w : ℕ → K) (e : K) (n : ℕ)
    (drop : ∀ i, w (i+1) ≤ w i) (h : ∀ i ≤ n, ∑ j ∈ range i, f j ≤ e) :
    ∑ i ∈ range n, w i * f i ≤ (w 0 - w n) * e + w n * ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih fun i hi => h i (by omega)
    have slack := mul_le_mul_of_nonneg_left (h (n+1) le_rfl) (sub_nonneg.mpr (drop n))
    rw [sum_range_succ] at slack
    rw [sum_range_succ, sum_range_succ]
    linarith only [prev, slack]

theorem abel (f g w : ℕ → K) (e : K) (n : ℕ) (pos : 0 ≤ w n)
    (drop : ∀ i, w (i+1) ≤ w i)
    (h : ∀ i ≤ n, ∑ j ∈ range i, f j ≤ (∑ j ∈ range i, g j) + e) :
    ∑ i ∈ range n, w i * f i ≤ (∑ i ∈ range n, w i * g i) + w 0 * e := by
  have bound (i : ℕ) (hi : i ≤ n) : ∑ j ∈ range i, (f j - g j) ≤ e := by
    rw [sum_sub_distrib]
    linarith only [h i hi]
  have low := abel_bound (fun j => f j - g j) w e n drop bound
  have high := mul_le_mul_of_nonneg_left (bound n le_rfl) pos
  simp only [mul_sub, sum_sub_distrib] at low high
  linarith only [low, high]

def primitive (x u : K) := 2 * (1+x) * u

/-- Only the two tangent inequalities between consecutive exponential
values are needed. The step size is bounded by s. -/
theorem tangent {x y u v s : K} (xpos : 0 ≤ x) (le : x ≤ y) (hi : y ≤ 202)
    (small : y-x ≤ s) (vpos : 0 ≤ v) (umax : u ≤ 1)
    (left : (1 + (y-x)) * v ≤ u) (right : (1 - (y-x)) * u ≤ v) :
    |v * (y^2 - x^2) - (primitive x u - primitive y v)| ≤ 405 * s * (y-x) := by
  have pos := sub_nonneg.mpr le
  have sp := pos.trans small
  have vu : v ≤ u := by linarith only [left, mul_nonneg pos vpos]
  have gap : u-v ≤ s := by linarith only [right, mul_le_of_le_one_right pos umax, small]
  have q : (y-x)^2 * v ≤ s * (y-x) := by
    apply (mul_le_of_le_one_right (sq_nonneg _) (vu.trans umax)).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right small pos
  have r : 2 * y * (u-v) * (y-x) ≤ 404 * s * (y-x) := by
    apply mul_le_mul_of_nonneg_right _ pos
    exact mul_le_mul (by linarith only [hi]) gap (sub_nonneg.mpr vu) (by norm_num)
  have f := mul_le_mul_of_nonneg_left left (add_nonneg zero_le_one xpos)
  have g := mul_le_mul_of_nonneg_left right (add_nonneg zero_le_one (xpos.trans le))
  unfold primitive
  rw [abs_le]
  constructor
  · linarith only [g, r, q]
  · linarith only [f, q, mul_nonneg sp pos]

structure Mesh (x w : ℕ → K) (s : K) : Prop where
  start : x 0 = 0
  initial : w 0 = 1
  next : w 1 = 1
  positive : ∀ i, 0 ≤ w i
  drop : Antitone w
  rise : Monotone x
  step : ∀ i, x (i+1) - x i ≤ s
  left : ∀ i, (1 + (x (i+1) - x i)) * w (i+1) ≤ w i
  right : ∀ i, (1 - (x (i+1) - x i)) * w i ≤ w (i+1)

variable {x w : ℕ → K} {s : K}

theorem Mesh.main (m : Mesh x w s) (n : ℕ) (hi : x n ≤ 202) :
    |(∑ i ∈ range n, w (i+1) * (x (i+1)^2 - x i^2)) -
      (2 - primitive (x n) (w n))| ≤ 405 * s * x n := by
  let F (i : ℕ) := primitive (x i) (w i)
  have bd := sum_le_sum (s := range n) fun i hi' =>
    tangent (m.start ▸ m.rise (Nat.zero_le i) : 0 ≤ x i) (m.rise (Nat.le_succ i))
      ((m.rise (mem_range.mp hi')).trans hi) (m.step i) (m.positive _)
      ((m.drop (Nat.zero_le i)).trans_eq m.initial) (m.left i) (m.right i)
  have bound := (abs_sum_le_sum_abs _ _).trans bd
  rw [sum_sub_distrib, sum_range_sub' F, ← mul_sum, sum_range_sub, m.start, sub_zero] at bound
  have two : F 0 = 2 := by simp [F, m.start, m.initial, primitive]
  rw [two] at bound
  exact bound

theorem Mesh.transfer (m : Mesh x w s) (n : ℕ) (hi : x n ≤ 202) (f : ℕ → K) (e : K)
    (partial_bound : ∀ i ≤ n, |(∑ j ∈ range i, f j) - x i^2| ≤ e) :
    |(∑ i ∈ range n, w (i+1) * f i) - (2 - primitive (x n) (w n))| ≤ e + 405 * s * x n := by
  let g (i : ℕ) := x (i+1)^2 - x i^2
  have sum (i : ℕ) : ∑ j ∈ range i, g j = x i^2 := by
    unfold g
    rw [sum_range_sub (fun j => x j^2), m.start, zero_pow (by decide : 2 ≠ 0), sub_zero]
  have drop (i : ℕ) : w (i+1+1) ≤ w (i+1) := m.drop (Nat.le_succ _)
  have pos := m.positive (n+1)
  have upper := abel f g (fun i => w (i+1)) e n pos drop fun i hi' => by
    rw [sum]
    linarith only [(abs_le.mp (partial_bound i hi')).2]
  have lower := abel g f (fun i => w (i+1)) e n pos drop fun i hi' => by
    rw [sum]
    linarith only [(abs_le.mp (partial_bound i hi')).1]
  rw [m.next, one_mul] at upper lower
  unfold g at upper lower
  obtain ⟨a,b⟩ := abs_le.mp (m.main n hi)
  rw [abs_le]
  constructor <;> linarith only [a, b, upper, lower]

theorem Mesh.upper (m : Mesh x w s) (n : ℕ) (hi : x n ≤ 202) (f : ℕ → K) (e : K)
    (partial_bound : ∀ i ≤ n, ∑ j ∈ range i, f j ≤ x i^2 + e) :
    ∑ i ∈ range n, w (i+1) * f i ≤ 2 + e + 405 * s * x n := by
  let g (i : ℕ) := x (i+1)^2 - x i^2
  have sum (i : ℕ) : ∑ j ∈ range i, g j = x i^2 := by
    unfold g
    rw [sum_range_sub (fun j => x j^2), m.start, zero_pow (by decide : 2 ≠ 0), sub_zero]
  have drop (i : ℕ) : w (i+1+1) ≤ w (i+1) := m.drop (Nat.le_succ _)
  have bd := abel f g (fun i => w (i+1)) e n (m.positive _) drop fun i hi' => by
    rw [sum]
    exact partial_bound i hi'
  rw [m.next, one_mul] at bd
  unfold g at bd
  have pos : 0 ≤ primitive (x n) (w n) :=
    mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg zero_le_one (m.start ▸ m.rise (Nat.zero_le n)))) (m.positive _)
  linarith only [pos, bd, (abs_le.mp (m.main n hi)).2]

end Andreev.Moments
