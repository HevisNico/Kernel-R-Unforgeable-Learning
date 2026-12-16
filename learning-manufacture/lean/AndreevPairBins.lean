module

public import AndreevTowerPairs

/-! # Grouping the ordered pairs by their product

The outer sum runs over the first residue, so every ordered pair has
exactly one place in it. All products are at most the square of the
box size. Initial segments also give ordinary hyperbolic cutoffs.
-/

@[expose] public section
namespace Andreev.Tower
open Finset Moments

variable {K : Type} [Field K] {k : ℕ}

def primesIn (X : ℕ) (a : GroupAt k) :=
  (range (X+1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod (step k)) = a.val

theorem in_box {X p : ℕ} {a : GroupAt k} (hp : p ∈ primesIn X a) : 0 < p ∧ p ≤ X :=
  ⟨(mem_filter.mp hp).2.1.pos, Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩

def box (X : ℕ) (a : GroupAt k) (u v : ℕ → K) (f : ℕ → K) :=
  (∑ p ∈ primesIn X a, u p * f p) +
    ∑ x : GroupAt k, ∑ p ∈ primesIn X x, ∑ r ∈ primesIn X (a/x), v p * v r * f (p*r)

def bin (X : ℕ) (a : GroupAt k) (u v : ℕ → K) (i : ℕ) :=
  box X a u v (fun m => if m = i+1 then 1 else 0)

theorem box_expansion (X : ℕ) (a : GroupAt k) (u v f : ℕ → K) (n : ℕ) :
    ∑ i ∈ range n, f (i+1) * bin X a u v i =
      box X a u v (fun m => if m ≤ n then f m else 0) := by
  have move (m : ℕ) (hm : 0 < m) (b : K) :
      ∑ i ∈ range n, f (i+1) * (b * if m = i+1 then 1 else 0) =
        b * if m ≤ n then f m else 0 := by
    by_cases h : m ≤ n
    · rw [sum_eq_single_of_mem (m-1) (mem_range.mpr (by omega)), Nat.sub_add_cancel hm,
        ite_eq_left rfl, mul_one, ite_eq_left h, mul_comm]
      intro i _ ne
      rw [ite_eq_right (by omega : m ≠ i+1), mul_zero, mul_zero]
    · rw [ite_eq_right h, mul_zero]
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [ite_eq_right (by omega : m ≠ i+1), mul_zero, mul_zero]
  unfold bin box
  simp only [mul_add, mul_sum, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun p hp => move p (in_box hp).1 _
  · rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    rw [sum_comm]
    exact sum_congr rfl fun r hr => move (p*r) (Nat.mul_pos (in_box hp).1 (in_box hr).1) _

theorem full_box (X : ℕ) (a : GroupAt k) (u v f : ℕ → K) :
    ∑ i ∈ range (X^2), f (i+1) * bin X a u v i = box X a u v f := by
  rw [box_expansion]
  unfold box
  dsimp only
  congr 1
  · exact sum_congr rfl fun p hp => by
      rw [ite_eq_left ((in_box hp).2.trans (Nat.le_self_pow (by decide : 2 ≠ 0) X))]
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hp => sum_congr rfl fun _ hr => by
      rw [sq, ite_eq_left (Nat.mul_le_mul (in_box hp).2 (in_box hr).2)]

theorem box_conv (X : ℕ) (a : GroupAt k) (u v f : ℕ → K)
    (mul : ∀ p r, 0 < p → 0 < r → f (p*r) = f p * f r) :
    box X a u v f = weights k X (fun p => u p * f p) a +
      conv (weights k X (fun p => v p * f p)) (weights k X (fun p => v p * f p)) a := by
  unfold box conv
  refine congrArg ((∑ p ∈ primesIn X a, u p * f p) + ·) ?_
  apply sum_congr rfl
  intro x _
  unfold weights
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [mul p r (in_box hp).1 (in_box hr).1]
  ring

theorem bin_nonneg [LinearOrder K] [IsStrictOrderedRing K] (X : ℕ) (a : GroupAt k)
    {u v : ℕ → K} (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p) (i : ℕ) :
    0 ≤ bin X a u v i := by
  have pos (m : ℕ) : (0:K) ≤ if m = i+1 then 1 else 0 := by split <;> norm_num
  exact add_nonneg (sum_nonneg fun p _ => mul_nonneg (hu p) (pos p))
    (sum_nonneg fun _ _ => sum_nonneg fun p _ => sum_nonneg fun r _ =>
      mul_nonneg (mul_nonneg (hv p) (hv r)) (pos (p*r)))

theorem weights_scale (k X : ℕ) (u : ℕ → K) (z : K) (a : GroupAt k) :
    weights k X (fun p => z * u p) a = z * weights k X u a := by
  unfold weights
  rw [mul_sum]

theorem conv_scale (u : GroupAt k → K) (z : K) (a : GroupAt k) :
    conv (fun x => z * u x) (fun x => z * u x) a = z^2 * conv u u a := by
  unfold conv
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The box uses unnormalized coefficients. The group formula multiplies
the first moment by N s and the second by N s². -/
theorem normalized (X : ℕ) (a : GroupAt k) (u v b w f : ℕ → K) (N s r : K)
    (mul : ∀ p t, 0 < p → 0 < t → f (p*t) = f p * f t)
    (first : ∀ p, w p = N * s * (v p * f p))
    (second : ∀ p, b p = N * s^2 * (u p * f p)) :
    (1+r)^2 * (N * weights k X b a + conv (weights k X w) (weights k X w) a) =
      N * ∑ i ∈ range (X^2), f (i+1) * (N * ((1+r)*s)^2 * bin X a u v i) := by
  have one : weights k X w = fun x => N * s * weights k X (fun p => v p * f p) x := by
    funext x
    rw [funext first]
    exact weights_scale _ _ _ _ _
  have two : weights k X b a = N * s^2 * weights k X (fun p => u p * f p) a := by
    rw [funext second]
    exact weights_scale _ _ _ _ _
  have rearrange (i : ℕ) : f (i+1) * (N * ((1+r)*s)^2 * bin X a u v i) =
      N * ((1+r)*s)^2 * (f (i+1) * bin X a u v i) := by ring
  simp_rw [rearrange]
  rw [← mul_sum, full_box, box_conv _ _ _ _ _ mul, one, two, conv_scale]
  ring

end Andreev.Tower
