module

public import SixFifthsCutBase
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order

/-! Cumulative counts of digit sets, as used in the section "Finding a cut
in an arbitrary order" of the six-fifths paper: `U(t) = |U ∩ [0,t)|` at
integer arguments, extended constantly outside `[0,n]` and by linear
interpolation on unit intervals. -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

/-- `S(t) = |S ∩ [0,t)|`. -/
def cnt (S : Finset ℕ) (t : ℕ) : ℕ := (S.filter (· < t)).card

/-- The number of elements of `S` in `[lo,hi)`. -/
def countIn (S : Finset ℕ) (lo hi : ℕ) : ℕ := (S.filter fun i => lo ≤ i ∧ i < hi).card

/-- The reflection `i ↦ n-1-i`. -/
def reflect (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun i => n - 1 - i

/-- One unit ramp. -/
def ramp (t : ℚ) : ℚ := min 1 (max 0 t)

/-- The cumulative count of `S`, interpolated linearly and constant outside its range. -/
def cum (S : Finset ℕ) (x : ℚ) : ℚ := ∑ s ∈ S, ramp (x - s)

theorem ramp_nonneg (t : ℚ) : 0 ≤ ramp t := le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (t : ℚ) : ramp t ≤ 1 := min_le_left _ _

theorem ramp_mono {s t : ℚ} (h : s ≤ t) : ramp s ≤ ramp t :=
  min_le_min_left _ (max_le_max_left _ h)

theorem ramp_of_nonpos {t : ℚ} (h : t ≤ 0) : ramp t = 0 := by
  unfold ramp; rw [max_eq_left h, min_eq_right zero_le_one]

theorem ramp_of_one_le {t : ℚ} (h : 1 ≤ t) : ramp t = 1 := by
  unfold ramp; rw [max_eq_right (by linarith), min_eq_left h]

theorem ramp_one_sub (t : ℚ) : ramp (1 - t) = 1 - ramp t := by
  unfold ramp
  rcases le_total t 0 with h | h
  · rw [max_eq_right (by linarith : (0:ℚ) ≤ 1 - t), min_eq_left (by linarith), max_eq_left h,
      min_eq_right zero_le_one]; ring
  rcases le_total t 1 with h' | h'
  · rw [max_eq_right (by linarith : (0:ℚ) ≤ 1 - t), min_eq_right (by linarith), max_eq_right h,
      min_eq_right h']
  rw [max_eq_left (by linarith : 1 - t ≤ 0), min_eq_right zero_le_one, max_eq_right h,
    min_eq_left h']; ring

theorem cum_nat (S : Finset ℕ) (k : ℕ) : cum S k = cnt S k := by
  unfold cum cnt
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · apply ramp_of_one_le
    have : ((s + 1 : ℕ) : ℚ) ≤ k := by exact_mod_cast h
    push_cast at this; linarith
  · apply ramp_of_nonpos
    have : (k : ℚ) ≤ s := by exact_mod_cast (not_lt.mp h)
    linarith

theorem cum_nonneg (S : Finset ℕ) (x : ℚ) : 0 ≤ cum S x :=
  sum_nonneg fun _ _ => ramp_nonneg _

theorem cum_le_card (S : Finset ℕ) (x : ℚ) : cum S x ≤ S.card := by
  unfold cum
  calc ∑ s ∈ S, ramp (x - s) ≤ ∑ _s ∈ S, (1 : ℚ) := sum_le_sum fun _ _ => ramp_le_one _
    _ = S.card := by simp

theorem cum_mono (S : Finset ℕ) {x y : ℚ} (h : x ≤ y) : cum S x ≤ cum S y :=
  sum_le_sum fun _ _ => ramp_mono (by linarith)

theorem cum_of_nonpos (S : Finset ℕ) {x : ℚ} (h : x ≤ 0) : cum S x = 0 := by
  unfold cum
  refine sum_eq_zero fun s _ => ramp_of_nonpos ?_
  have : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  linarith

theorem cum_of_le {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) {x : ℚ} (h : (n : ℚ) ≤ x) :
    cum S x = S.card := by
  unfold cum
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_congr rfl fun s hs => ramp_of_one_le ?_
  have : ((s + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast mem_range.mp (hS hs)
  push_cast at this; linarith

private theorem cum_range (N : ℕ) (z : ℚ) : cum (range N) z = max 0 (min z N) := by
  induction N with
  | zero => simp [cum]
  | succ N ih =>
    unfold cum at ih ⊢
    rw [sum_range_succ, ih]
    unfold ramp
    push_cast
    have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
    rcases le_total z N with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : z ≤ N + 1), max_eq_left (by linarith : z - N ≤ 0),
        min_eq_right zero_le_one, add_zero]
    rcases le_total z (N + 1) with h' | h'
    · rw [min_eq_right h, min_eq_left h', max_eq_right (by linarith : (0:ℚ) ≤ z - N),
        min_eq_right (by linarith : z - N ≤ 1), max_eq_right hN, max_eq_right (by linarith : (0:ℚ) ≤ z)]
      ring
    rw [min_eq_right h, min_eq_right h', max_eq_right (by linarith : (0:ℚ) ≤ z - N),
      min_eq_left (by linarith : 1 ≤ z - N), max_eq_right hN, max_eq_right (by linarith : (0:ℚ) ≤ N + 1)]

private theorem cum_diff_le_of_subset {S T : Finset ℕ} (hST : S ⊆ T) {x y : ℚ} (h : x ≤ y) :
    cum S y - cum S x ≤ cum T y - cum T x := by
  unfold cum
  rw [← sum_sdiff hST, ← sum_sdiff hST (f := fun s : ℕ => ramp (x - s))]
  have : 0 ≤ ∑ s ∈ T \ S, ramp (y - s) - ∑ s ∈ T \ S, ramp (x - s) := by
    rw [← sum_sub_distrib]
    exact sum_nonneg fun _ _ => sub_nonneg.mpr (ramp_mono (by linarith))
  linarith

theorem cum_lip (S : Finset ℕ) {x y : ℚ} (h : x ≤ y) : cum S y - cum S x ≤ y - x := by
  have hS : S ⊆ range (S.sup id + 1) := fun s hs =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hs))
  refine (cum_diff_le_of_subset hS h).trans ?_
  rw [cum_range, cum_range]
  set N : ℚ := ((S.sup id + 1 : ℕ) : ℚ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  rcases le_total y N with h1 | h1
  · rw [min_eq_left h1, min_eq_left (h.trans h1)]
    rcases le_total y 0 with h2 | h2
    · rw [max_eq_left h2, max_eq_left (h.trans h2)]; linarith
    rw [max_eq_right h2]
    rcases le_total x 0 with h3 | h3
    · rw [max_eq_left h3]; linarith
    rw [max_eq_right h3]
  rw [min_eq_right h1, max_eq_right hN]
  rcases le_total x N with h2 | h2
  · rw [min_eq_left h2]
    rcases le_total x 0 with h3 | h3
    · rw [max_eq_left h3]; linarith
    rw [max_eq_right h3]; linarith
  rw [min_eq_right h2, max_eq_right hN]; linarith

theorem cumFn {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) : CumFn (cum S) n S.card where
  zero := cum_of_nonpos S le_rfl
  top := cum_of_le hS le_rfl
  nonneg := cum_nonneg S
  le_tot := cum_le_card S
  mono := fun _ _ h => cum_mono S h
  lip := fun _ _ h => cum_lip S h

theorem cum_reflect {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) (x : ℚ) :
    cum (reflect n S) x = S.card - cum S (n - x) := by
  unfold cum reflect
  rw [sum_image]
  · rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← sum_sub_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.mp (hS hs)
    have : ((n - 1 - s : ℕ) : ℚ) = n - 1 - s := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, ← ramp_one_sub]
    ring_nf
  intro i hi j hj h
  have := mem_range.mp (hS hi)
  have := mem_range.mp (hS hj)
  simp only at h
  omega

theorem reflect_sub {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) : reflect n S ⊆ range n := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  have := mem_range.mp (hS hi)
  exact mem_range.mpr (by omega)

theorem reflect_card {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) : (reflect n S).card = S.card := by
  apply card_image_of_injOn
  intro i hi j hj h
  have := mem_range.mp (hS hi)
  have := mem_range.mp (hS hj)
  simp only at h
  omega

theorem mem_reflect {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) {i : ℕ} :
    i ∈ reflect n S ↔ i < n ∧ n - 1 - i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    have := mem_range.mp (hS hj)
    exact ⟨by omega, by rwa [show n - 1 - (n - 1 - j) = j by omega]⟩
  rintro ⟨hi, h⟩
  exact mem_image.mpr ⟨n - 1 - i, h, by omega⟩

theorem cnt_le_cnt (S : Finset ℕ) {s t : ℕ} (h : s ≤ t) : cnt S s ≤ cnt S t :=
  card_le_card fun i hi => by
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, by omega⟩

theorem cnt_le (S : Finset ℕ) (t : ℕ) : cnt S t ≤ S.card := card_filter_le _ _

theorem countIn_add {S : Finset ℕ} {lo hi : ℕ} (h : lo ≤ hi) :
    countIn S lo hi + cnt S lo = cnt S hi := by
  unfold countIn cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hi, -, h2⟩ | ⟨hi, h2⟩) <;> exact ⟨hi, by omega⟩
    rintro ⟨hi, h2⟩
    by_cases h3 : lo ≤ i
    · exact Or.inl ⟨hi, h3, h2⟩
    exact Or.inr ⟨hi, by omega⟩
  rw [disjoint_left]
  intro i h1 h2
  simp only [mem_filter] at h1 h2
  omega

theorem countIn_top {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) {lo : ℕ} (h : lo ≤ n) :
    countIn S lo n + cnt S lo = S.card := by
  rw [countIn_add h]
  unfold cnt
  congr 1
  exact filter_true_of_mem fun i hi => mem_range.mp (hS hi)

theorem cnt_top {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) {t : ℕ} (h : n ≤ t) :
    cnt S t = S.card := by
  unfold cnt
  congr 1
  exact filter_true_of_mem fun i hi => by have := mem_range.mp (hS hi); omega

/-- The count in `[lo,hi)` is at least the difference of cumulative counts. -/
theorem countIn_ge (S : Finset ℕ) (lo hi : ℕ) :
    cum S hi - cum S lo ≤ countIn S lo hi := by
  rw [cum_nat, cum_nat]
  rcases le_total lo hi with h | h
  · have := countIn_add (S := S) h
    have : (countIn S lo hi : ℚ) + cnt S lo = cnt S hi := by exact_mod_cast this
    linarith
  have := cnt_le_cnt S h
  have : (cnt S hi : ℚ) ≤ cnt S lo := by exact_mod_cast this
  have : (0 : ℚ) ≤ countIn S lo hi := Nat.cast_nonneg _
  linarith

theorem cum_eq_of_le {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) (k : ℕ) :
    cum S (min n k : ℕ) = cum S k := by
  rcases le_total n k with h | h
  · rw [min_eq_left h, cum_of_le hS le_rfl, cum_of_le hS (by exact_mod_cast h)]
  rw [min_eq_right h]

end SixFifths.Cut
