import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Product laws for a simultaneous frame

In *When can one network certify a memory law for all networks?*, latent states
are independent across vertices and reports are independent given the states.
We integrate out the reports, then the states, to obtain total mass one and
the common second moment of every non-loop edge likelihood ratio.
-/

namespace MemoryProbe

noncomputable section

open Finset Function

variable {V X Y : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem product_mass (P : V → X → ℝ) (hP : ∀ i, ∑ z, P i z = 1) :
    ∑ x : V → X, ∏ i, P i (x i) = 1 := by
  rw [← Fintype.prod_sum P]
  simp [hP]

/-- The prior on all vertex assignments has mass one. -/
theorem prod_prior_sum (π : X → ℝ) (hπ : ∑ a, π a = 1) :
    ∑ x : V → X, ∏ i, π (x i) = 1 :=
  product_mass (fun _ => π) (fun _ => hπ)

/-- Exchange a coordinate with a fresh draw from its own distribution. -/
private theorem refresh (P : V → X → ℝ) (hP : ∀ i, ∑ z, P i z = 1)
    (i : V) (F : (V → X) → ℝ) :
    (∑ x : V → X, (∏ j, P j (x j)) * F x) =
      ∑ x : V → X, (∏ j, P j (x j)) * ∑ z, P i z * F (update x i z) := by
  let swap : Equiv.Perm ((V → X) × X) :=
    { toFun := fun t => (update t.1 i t.2, t.1 i)
      invFun := fun t => (update t.1 i t.2, t.1 i)
      left_inv := by intro t; simp
      right_inv := by intro t; simp }
  let M := fun t : (V → X) × X => (∏ j, P j (t.1 j)) * (P i t.2 * F t.1)
  have he (x : V → X) (z : X) :
      (∏ j, P j (update x i z j)) * P i (x i) = (∏ j, P j (x j)) * P i z := by
    have hu : (∏ j ∈ univ.erase i, P j (update x i z j)) =
        ∏ j ∈ univ.erase i, P j (x j) := by
      exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
    rw [← mul_prod_erase _ (fun j => P j (update x i z j)) (mem_univ i),
      ← mul_prod_erase _ (fun j => P j (x j)) (mem_univ i), update_self, hu]
    ac_rfl
  calc
    _ = ∑ t, M t := by
      rw [Fintype.sum_prod_type]
      simp only [M, ← mul_sum, ← sum_mul, hP, one_mul]
    _ = ∑ t, M (swap t) := (Equiv.sum_comp swap M).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      change (∏ j, P j (update x i z j)) * (P i (x i) * F (update x i z)) = _
      rw [← mul_assoc, he, mul_assoc]

/-- A fresh independent state at one vertex leaves the product prior unchanged. -/
theorem resample (π : X → ℝ) (hπ : ∑ a, π a = 1) (i : V) (F : (V → X) → ℝ) :
    (∑ x : V → X, (∏ j, π (x j)) * F x) =
      ∑ x : V → X, (∏ j, π (x j)) * ∑ z, π z * F (update x i z) :=
  refresh (fun _ => π) (fun _ => hπ) i F

private theorem one_coord (P : V → X → ℝ) (hP : ∀ i, ∑ z, P i z = 1)
    (i : V) (F : X → ℝ) :
    (∑ x : V → X, (∏ j, P j (x j)) * F (x i)) = ∑ z, P i z * F z := by
  rw [refresh P hP i (fun x => F (x i))]
  simp only [update_self, ← sum_mul, product_mass P hP, one_mul]

private theorem two_coords (π : X → ℝ) (hπ : ∑ a, π a = 1)
    (i j : V) (hij : i ≠ j) (F : X → X → ℝ) :
    (∑ x : V → X, (∏ u, π (x u)) * F (x i) (x j)) =
      ∑ a, π a * ∑ b, π b * F a b := by
  rw [resample π hπ j (fun x => F (x i) (x j))]
  simp only [update_self, update_of_ne hij]
  exact one_coord (fun _ => π) (fun _ => hπ) i (fun a => ∑ b, π b * F a b)

variable [Fintype Y] (E : Finset (V × V)) (π : X → ℝ) (μ : Y → ℝ) (L : X → X → Y → ℝ)

/-- Joint mass of a word and a vertex assignment. Letters off the probe
are independent dummy observations drawn from the reference law `μ`. -/
def frame (w : V × V → Y) (x : V → X) : ℝ :=
  (∏ e, μ (w e)) * (∏ i, π (x i)) * ∏ e ∈ E, L (x e.1) (x e.2) (w e)

/-- Second moment of the likelihood ratio under independent endpoints and
a reference letter. This is the scale `κ` of the probe. -/
def scale : ℝ := ∑ a, π a * ∑ b, π b * ∑ y, μ y * L a b y ^ 2

private def report (x : V → X) (e : V × V) (y : Y) : ℝ :=
  μ y * if e ∈ E then L (x e.1) (x e.2) y else 1

omit [Fintype X] [Fintype Y] in
private theorem frame_product (w : V × V → Y) (x : V → X) :
    frame E π μ L w x = (∏ i, π (x i)) * ∏ e, report E μ L x e (w e) := by
  simp only [frame, report, prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter]
  ac_rfl

variable (hπ : ∑ a, π a = 1) (hμ : ∑ y, μ y = 1)
    (hrow : ∀ a b, ∑ y, μ y * L a b y = 1)

omit [Fintype V] [Fintype X] in
include hμ hrow in
private theorem report_mass (x : V → X) (e : V × V) :
    ∑ y, report E μ L x e y = 1 := by
  by_cases he : e ∈ E
  · simp [report, he, hrow]
  · simp [report, he, hμ]

include hπ hμ hrow in
/-- The frame has total mass one. -/
theorem frame_sum :
    ∑ w, ∑ x, frame E π μ L w x = 1 := by
  rw [sum_comm]
  simp only [frame_product, ← mul_sum, product_mass _ (report_mass E μ L hμ hrow _), mul_one]
  exact prod_prior_sum π hπ

include hπ hμ hrow in
/-- Under the frame law the mean likelihood ratio of any non-loop edge
is the same `scale`, regardless of the other edges of the graph. -/
theorem frame_moment (e : V × V) (he : e ∈ E) (hne : e.1 ≠ e.2) :
    (∑ w, ∑ x, frame E π μ L w x * L (x e.1) (x e.2) (w e)) = scale π μ L := by
  have hw (x : V → X) :
      (∑ w, frame E π μ L w x * L (x e.1) (x e.2) (w e)) =
      (∏ i, π (x i)) * ∑ y, μ y * L (x e.1) (x e.2) y ^ 2 := by
    simp only [frame_product, mul_assoc, ← mul_sum]
    rw [one_coord _ (report_mass E μ L hμ hrow x) e (L (x e.1) (x e.2))]
    simp only [report, he, ite_true, sq, mul_assoc]
  rw [sum_comm]
  simp_rw [hw]
  exact two_coords π hπ e.1 e.2 hne (fun a b => ∑ y, μ y * L a b y ^ 2)

/-- A normalized row contains a nonzero likelihood, so the scale is positive. -/
theorem scale_pos (hπ : ∑ a, π a = 1) (hp : ∀ a, 0 < π a) (hq : ∀ y, 0 < μ y)
    (hrow : ∀ a b, ∑ y, μ y * L a b y = 1) : 0 < scale π μ L := by
  obtain ⟨x, hx, _⟩ := exists_ne_zero_of_sum_ne_zero (hπ.trans_ne one_ne_zero)
  refine sum_pos (fun a _ => mul_pos (hp a) ?_) ⟨x, hx⟩
  refine sum_pos (fun b _ => mul_pos (hp b) ?_) ⟨x, hx⟩
  obtain ⟨y, hy, hne⟩ := exists_ne_zero_of_sum_ne_zero ((hrow a b).trans_ne one_ne_zero)
  apply sum_pos' (fun z _ => mul_nonneg (hq z).le (sq_nonneg _))
  exact ⟨y, hy, mul_pos (hq y) (sq_pos_of_ne_zero (right_ne_zero_of_mul hne))⟩

/-- If all positive likelihoods equal `k`, their second moment is `k`. -/
theorem scale_of_flat (hπ : ∑ a, π a = 1) (hrow : ∀ a b, ∑ y, μ y * L a b y = 1)
    (hL : ∀ a b y, 0 ≤ L a b y)
    (k : ℝ) (hflat : ∀ a b y, 0 < L a b y → L a b y = k) : scale π μ L = k := by
  have he (a b : X) (y : Y) : μ y * L a b y ^ 2 = μ y * L a b y * k := by
    rcases (hL a b y).eq_or_lt with hz | hp
    · simp [← hz]
    · rw [hflat a b y hp, sq, mul_assoc]
  simp only [scale, he, ← sum_mul, hrow, hπ, one_mul]

end

end MemoryProbe
