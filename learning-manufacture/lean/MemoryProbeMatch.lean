import MemoryProbeSupport
import MemoryProbeMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the information scale after separate letter permutations

Equations (13)–(14) of *When can one network certify a memory law for all
networks?* The two endpoints retain independently. We first sum the four
retention cases, then optimize the matched score by a pointwise sum of
squares. The argument works with different permutations at each position.
-/

noncomputable section

namespace MemoryProbe.Match

open Finset Equiv

variable {X Y : Type} [Fintype X] [Fintype Y]
    {π : X → ℝ} {μ : Y → ℝ} {L : X → X → Y → ℝ}

/-- The probability of the second letter divided by its marginal,
conditional on the original endpoints. Each endpoint either survives
or is sampled afresh. -/
def nextLetter (π : X → ℝ) (L : X → X → Y → ℝ) (s t : ℝ) (a b : X) (j : Y) : ℝ :=
  s * t * L a b j + s * (1 - t) * (∑ z, π z * L a z j) +
    (1 - s) * t * (∑ x, π x * L x b j) +
    (1 - s) * (1 - t) * (∑ x, π x * ∑ z, π z * L x z j)

theorem next_eq (B : Balanced π μ L) (s t : ℝ) (a b : X) (j : Y) :
    nextLetter π L s t a b j = 1 - s*t + s*t * L a b j := by
  simp only [nextLetter, B.src, B.tgt, mul_one, B.mass]
  ring

/-- A common edge at two times, with joint survival probability `r`. -/
def table (π : X → ℝ) (μ : Y → ℝ) (L : X → X → Y → ℝ) (r : ℝ) (i j : Y) : ℝ :=
  μ i * μ j * (1 - r + r * ∑ a, π a * ∑ b, π b * (L a b i * L a b j))

theorem pair_law (B : Balanced π μ L) (s t : ℝ) (i j : Y) :
    (∑ a, π a * ∑ b, π b * ((μ i * L a b i) * (μ j * nextLetter π L s t a b j))) =
      table π μ L (s*t) i j := by
  have split (a b : X) :
      μ i * L a b i * (μ j * nextLetter π L s t a b j) =
        μ i * μ j * ((1 - s*t) * L a b i + s*t * (L a b i * L a b j)) := by
    rw [next_eq B]
    ring
  simp_rw [split]
  have pull (a : X) :
      (∑ b, π b * (μ i * μ j * ((1 - s*t) * L a b i + s*t * (L a b i * L a b j)))) =
        μ i * μ j * (1 - s*t + s*t * ∑ b, π b * (L a b i * L a b j)) := by
    simp only [mul_left_comm (π _) (μ i * μ j), ← mul_sum, mul_add, sum_add_distrib,
      mul_left_comm (π _) (1 - s*t), mul_left_comm (π _) (s*t), B.src, mul_one]
  simp_rw [pull]
  simp only [table, mul_left_comm (π _) (μ i * μ j), ← mul_sum, mul_add, sum_add_distrib,
    mul_left_comm (π _) (s*t), ← sum_mul, B.mass, one_mul]

/-- Matched score for a proposed alignment of the two alphabets. -/
def score (p q : Y → ℝ) (M : Y → Y → ℝ) (σ : Perm Y) : ℝ :=
  ∑ i, 2 * M i (σ i) / (p i + q (σ i))

/-- The diagonal alignment reaches the exact maximum. -/
theorem diagonal (B : Balanced π μ L) (r : ℝ) :
    score μ μ (table π μ L r) 1 = 1 + r * (scale π μ L - 1) := by
  have term (i : Y) : 2 * table π μ L r i i / (μ i + μ i) =
      (1-r) * μ i + r * (∑ a, π a * ∑ b, π b * (μ i * L a b i ^ 2)) := by
    have e : (∑ a, π a * ∑ b, π b * (μ i * L a b i ^ 2)) =
        μ i * ∑ a, π a * ∑ b, π b * (L a b i * L a b i) := by
      simp only [sq, mul_left_comm (π _) (μ i), ← mul_sum]
    rw [e, table]
    have hi := B.letter i
    rw [← two_mul]
    field_simp
  simp only [score, Perm.one_apply, term, sum_add_distrib, ← mul_sum, B.norm]
  have e : (∑ i, ∑ a, π a * ∑ b, π b * (μ i * L a b i ^ 2)) = scale π μ L := by
    rw [sum_comm]
    simp only [← mul_sum, scale]
    exact sum_congr rfl fun a _ => congrArg (π a * ·) (by rw [sum_comm]; simp [mul_sum])
  rw [e]
  ring

private theorem square_bound {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (u v : ℝ) :
    4 * (m*n) * (u*v) ≤ (m+n) * (m*(u*u) + n*(v*v)) := by
  have h := mul_nonneg (mul_pos hm hn).le (sq_nonneg (u-v))
  linarith only [h, sq_nonneg (m*u - n*v)]

private theorem entry (B : Balanced π μ L) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (i j : Y) :
    2 * (2 * table π μ L r i j / (μ i + μ j)) ≤
      2 * table π μ L r i i / (μ i + μ i) + 2 * table π μ L r j j / (μ j + μ j) := by
  have hi := B.letter i
  have hj := B.letter j
  let G := fun u v => ∑ a, π a * ∑ b, π b * (L a b u * L a b v)
  have gram : 4 * (μ i * μ j) * G i j ≤
      (μ i + μ j) * (μ i * G i i + μ j * G j j) := by
    simp only [G, mul_sum, ← sum_add_distrib, mul_left_comm (4 * (μ i * μ j)) (π _),
      mul_left_comm (μ i) (π _), mul_left_comm (μ j) (π _), ← mul_add,
      mul_left_comm (μ i + μ j) (π _)]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (square_bound hi hj _ _) (B.prior b).le) (B.prior a).le
  have base := mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg (μ i - μ j))
  have diag (u) : 2 * table π μ L r u u / (μ u + μ u) = μ u * (1-r + r * G u u) := by
    rw [table, ← two_mul]
    have := B.letter u
    dsimp [G]
    field_simp
  rw [diag, diag, ← mul_div_assoc, div_le_iff₀ (add_pos hi hj)]
  change 2 * (2 * (μ i * μ j * (1 - r + r * G i j))) ≤ _
  linarith only [base, mul_le_mul_of_nonneg_left gram hr]

/-- Every matching is bounded by the diagonal, including for nonuniform
marginals. The proof sums the two diagonal contributions over a permutation. -/
theorem optimal (B : Balanced π μ L) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (σ : Perm Y) : score μ μ (table π μ L r) σ ≤ 1 + r * (scale π μ L - 1) := by
  rw [← diagonal B]
  let d := fun i => 2 * table π μ L r i i / (μ i + μ i)
  have h := sum_le_sum (s := univ) (fun i _ => entry B hr hr' i (σ i))
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp σ d] at h
  simp only [score, Perm.one_apply]
  linarith only [h]

/-- The measured maximum, independent of both local codings (13).
The permutations send recorded names to the common underlying alphabet. -/
theorem matched (B : Balanced π μ L) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p q : Perm Y) :
    IsGreatest (Set.range (score (μ ∘ p) (μ ∘ q)
      (fun i j => table π μ L r (p i) (q j)))) (1 + r * (scale π μ L - 1)) := by
  constructor
  · refine ⟨p.trans q.symm, ?_⟩
    rw [← diagonal B]
    apply Fintype.sum_equiv p
    intro i
    simp
  rintro _ ⟨σ, rfl⟩
  let τ := p.symm.trans (σ.trans q)
  refine le_trans (le_of_eq ?_) (optimal B hr hr' τ)
  apply Fintype.sum_equiv p
  intro i
  simp [τ]

/-- At lag zero in the survival parameter the reference table is a product.
This also gives the matched baseline on independent positions. -/
theorem independent (B : Balanced π μ L) (p q : Perm Y) :
    IsGreatest (Set.range (score (μ ∘ p) (μ ∘ q)
      (fun i j => μ (p i) * μ (q j)))) 1 := by
  simpa [table] using matched B (le_refl 0) zero_le_one p q

/-- The three candidate ratios in (14) are considered without a time arrow.
When the adjacent excess is positive the outer pair is uniquely smallest. -/
theorem recover {a k : ℝ} (ha : 0 < a) (ha' : a < 1) (hk : 1 < k)
    (x y z : ℝ) (hx : x = a * (k - 1)) (hy : y = a * (k - 1))
    (hz : z = a^2 * (k - 1)) :
    0 < z ∧ z < x ∧ z < y ∧ z / x = a ∧
      1 + max (x*y/z) (max (x*z/y) (y*z/x)) = k := by
  subst x y z
  have hp := sub_pos.mpr hk
  have hlt : a^2 * (k-1) < a * (k-1) := mul_lt_mul_of_pos_right (by nlinarith) hp
  have e : a * (k-1) * (a * (k-1)) / (a^2 * (k-1)) = k-1 := by field_simp
  have e' : a * (k-1) * (a^2 * (k-1)) / (a * (k-1)) = a^2 * (k-1) := by field_simp
  refine ⟨mul_pos (sq_pos_of_pos ha) hp, hlt, hlt, by field_simp, ?_⟩
  rw [e, e', max_self, max_eq_left (hlt.trans (mul_lt_of_lt_one_left hp ha')).le]
  ring

/-- For a nonconstant channel the excess in a same-edge matched score
is strictly positive at every positive joint survival probability. -/
theorem scale_gt_one (B : Balanced π μ L)
    (hne : ∃ a b c d i, L a b i ≠ L c d i) : 1 < scale π μ L := by
  let v (a b : X) := ∑ i, μ i * (L a b i - 1)^2
  have n (a b) : 0 ≤ v a b := sum_nonneg fun i _ =>
    mul_nonneg (B.letter i).le (sq_nonneg _)
  have ex : ∃ a b i, L a b i ≠ 1 := by
    obtain ⟨a,b,c,d,i,h⟩ := hne
    by_cases e : L a b i = 1
    · exact ⟨c,d,i,fun h' => h (e.trans h'.symm)⟩
    exact ⟨a,b,i,e⟩
  obtain ⟨a,b,i,hi⟩ := ex
  have p : 0 < v a b := sum_pos'
    (fun j _ => mul_nonneg (B.letter j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (B.letter i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩
  have nn (x y) : 0 ≤ π y * v x y := mul_nonneg (B.prior y).le (n x y)
  have pos : 0 < ∑ x, π x * ∑ y, π y * v x y :=
    sum_pos' (fun x _ => mul_nonneg (B.prior x).le (sum_nonneg fun y _ => nn x y))
      ⟨a, mem_univ _, mul_pos (B.prior a) (sum_pos' (fun y _ => nn a y)
        ⟨b, mem_univ _, mul_pos (B.prior b) p⟩)⟩
  have row (x y) : v x y = (∑ j, μ j * L x y j ^ 2) - 1 := by
    have e (j) : μ j * (L x y j - 1)^2 =
        μ j * L x y j ^ 2 - 2 * (μ j * L x y j) + μ j := by ring
    simp only [v, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, B.row, B.norm]
    ring
  simp only [row, mul_sub, mul_one, sum_sub_distrib, B.mass] at pos
  exact sub_pos.mp pos

/-- Distinguish same-edge slots from positions with independent reports
by the matched score alone. A zero survival parameter represents the
product table. -/
theorem same_edge (B : Balanced π μ L) (hne : ∃ a b c d i, L a b i ≠ L c d i)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p q : Perm Y) :
    (∃ σ, 1 < score (μ ∘ p) (μ ∘ q) (fun i j => table π μ L r (p i) (q j)) σ) ↔
      0 < r := by
  obtain ⟨⟨σ, hσ⟩, upper⟩ := matched B hr hr' p q
  constructor
  · rintro ⟨τ, hτ⟩
    have h := hτ.trans_le (upper (Set.mem_range_self τ))
    exact hr.lt_of_ne (by rintro rfl; simp at h)
  intro h
  exact ⟨σ, hσ.symm ▸ lt_add_of_pos_right _ (mul_pos h (sub_pos.mpr (scale_gt_one B hne)))⟩

end MemoryProbe.Match
