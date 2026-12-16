module

public import AndreevCharacters

/-! # A second moment for translates of the three cubic classes

Center their three indicator functions and sum over all classes. For
distinct shifts the equal-class positions inject into the set of cubes
by a fractional linear map. The resulting bound is sufficient to choose
the root cosets without a character sum estimate of degree D.
-/

@[expose] public section
noncomputable section
namespace Andreev.Cubic
open Finset
open scoped Classical

variable {K : Type} [Field K] (t : Coord K 3)

def score (a i : ZMod 3) : ℤ := if a = i then 2 else -1

def tag (x : K) (i : ZMod 3) : ℤ := if x = 0 then 0 else score (t.val x) i

theorem dot : ∀ a b : ZMod 3,
    (∑ i, score a i * score b i) = 9 * (if a = b then 1 else 0) - 3 := by decide

theorem diagonal (x : K) : ∑ i, tag t x i * tag t x i ≤ 6 := by
  by_cases hx : x = 0
  · simp [hx, tag]
  simp only [tag, hx, ↓reduceIte, dot]
  decide

variable [Fintype K]

def matchAt (y z x : K) := x ≠ z ∧ (x-y)/(x-z) ∈ powers K 3

theorem match_bound (x y z : K) :
    (∑ i, tag t (x-y) i * tag t (x-z) i) ≤
      9 * (if matchAt y z x then 1 else 0) - 3 + 3 * (if x = z then 1 else 0) := by
  by_cases h : x = z
  · simp [h, tag, matchAt]
  have hz := sub_ne_zero.mpr h
  have eq : matchAt y z x ↔ ∃ w, (x-y)/(x-z) = w ^ 3 := by
    simp [matchAt, h, powers, eq_comm]
  by_cases g : x = y
  · have hm := eq.mpr ⟨0, by simp [g]⟩
    rw [ite_eq_left hm, ite_eq_right h, g]
    simp [tag]
  have hy := sub_ne_zero.mpr g
  rw [← t.kernel (div_ne_zero hy hz), t.div hy hz, sub_eq_zero] at eq
  simp only [tag, hy, hz, ↓reduceIte, dot, eq, h, mul_zero, add_zero, le_refl]

theorem match_count {y z : K} (hne : y ≠ z) :
    (univ.filter fun x => matchAt y z x).card ≤ (powers K 3).card := by
  apply card_le_card_of_injOn (fun x => (x-y)/(x-z))
  · exact fun _ hx => (mem_filter.mp hx).2.2
  intro x hx a ha he
  have e := (div_eq_div_iff (sub_ne_zero.mpr (mem_filter.mp hx).2.1)
    (sub_ne_zero.mpr (mem_filter.mp ha).2.1)).mp he
  have p : (x-a) * (y-z) = 0 := by
    calc
      _ = (x-y)*(a-z) - (a-y)*(x-z) := by ring
      _ = 0 := sub_eq_zero.mpr e
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right (sub_ne_zero.mpr hne))

variable {ζ : K} (hz : IsPrimitiveRoot ζ 3)
include hz

theorem cross {y z : K} (hne : y ≠ z) :
    ∑ x, ∑ i, tag t (x-y) i * tag t (x-z) i ≤ 12 := by
  apply le_trans (sum_le_sum (s := univ) fun x _ => match_bound t x y z)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_boole,
    sum_boole, sum_const, card_univ, nsmul_eq_mul]
  have h := (match_count hne).trans (powers_bound (by decide) hz)
  have he : (univ.filter fun x : K => x = z).card = 1 := by
    have heq : (univ.filter fun x : K => x = z) = {z} := by ext; simp
    rw [heq, card_singleton]
  rw [he]
  omega

theorem row (S : Finset K) (y : K) (hy : y ∈ S) :
    ∑ z ∈ S, ∑ x, ∑ i, tag t (x-y) i * tag t (x-z) i ≤ 18 * (Fintype.card K : ℤ) := by
  rw [← add_sum_erase _ _ hy]
  have d := sum_le_sum (s := univ) fun x _ => diagonal t (x-y)
  have r := sum_le_sum (s := S.erase y) fun z hz' => cross t hz (Ne.symm (mem_erase.mp hz').1)
  rw [sum_const, nsmul_eq_mul, card_univ] at d
  rw [sum_const, nsmul_eq_mul] at r
  have := card_le_univ (S.erase y)
  omega

def energy (t : Coord K 3) (S : Finset K) (x : K) := ∑ i, (∑ y ∈ S, tag t (x-y) i) ^ 2

theorem second_moment (S : Finset K) :
    ∑ x, energy t S x ≤ (S.card : ℤ) * (18 * Fintype.card K) := by
  have e (x : K) : energy t S x =
      ∑ y ∈ S, ∑ z ∈ S, ∑ i, tag t (x-y) i * tag t (x-z) i := by
    simp only [energy, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [e]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  rw [sum_comm]
  exact row t hz S y hy

theorem sparse (S : Finset K) (hS : 0 < S.card)
    (large : ∀ x ∈ S, (S.card : ℤ) ≤ ∑ y ∈ S, tag t (x-y) 0) :
    S.card ^ 2 ≤ 18 * Fintype.card K := by
  have lower (x : K) (hx : x ∈ S) : (S.card : ℤ) ^ 2 ≤ energy t S x := by
    have e := large x hx
    refine le_trans ((sq_le_sq₀ (Int.natCast_nonneg _) ((Int.natCast_nonneg _).trans e)).mpr e) ?_
    exact single_le_sum (f := fun i => (∑ y ∈ S, tag t (x-y) i) ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ 0)
  have h := (sum_le_sum lower).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun x _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans (second_moment t hz S))
  rw [sum_const, nsmul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left _ hS
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
  exact h

end Andreev.Cubic
