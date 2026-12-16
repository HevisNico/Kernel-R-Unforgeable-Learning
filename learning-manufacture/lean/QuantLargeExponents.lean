module

public import Mathlib

/-!
# Exponents whose bounded sums are distinct

This file formalizes the first paragraph of the subsection "An explicit list for bounded-degree
minors" of the note "Quantified derandomization for polynomials and depth-three circuits":
integers `e_1, …, e_n` of magnitude `(n+1)^{O_D(1)}` such that sums of at most `D` of them, with
repetition, are distinct for distinct multisets.

We use `B = 1 + D n^{2D}` and `e_i = ∑_{j < 2D} i^j B^j` (`i = 1, …, n`). The digits of
`∑ α_i e_i` in base `B` are the power sums `p_j(α) = ∑ α_i i^j`, `j < 2D`, without carry. The
multiset `α` (of size at most `D`) is recovered from these power sums: the union of the supports
of two such multisets has at most `2D` points, and a Vandermonde matrix on at most `2D` distinct
nodes is invertible.

*Deviation from the note.* The note takes the digits `j = 0, …, D` (with `B = 1 + D n^D`) and
recovers the multiset from its length and first `D` power sums by Newton's identities. We take
the digits `j < 2D` instead, so that injectivity follows from the invertibility of a Vandermonde
matrix (`Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero`). The magnitude is still
`(n+1)^{O_D(1)}`, which is all that is used.
-/

@[expose] public section

namespace Quant.Large

open Finset

/-- The digit base `B = D n^{2D} + 1`. -/
def digitBase (D n : ℕ) : ℕ := D * n ^ (2 * D) + 1

/-- The exponents `e_i = ∑_{j < 2D} i^j B^j` (with `i` shifted to start at one). -/
def expo (D n : ℕ) (i : Fin n) : ℕ :=
  ∑ j ∈ range (2 * D), ((i : ℕ) + 1) ^ j * digitBase D n ^ j

/-- The power sums `p_j(α) = ∑_i α_i i^j` of an exponent vector viewed as a multiset. -/
def powerSumNat {n : ℕ} (α : Fin n →₀ ℕ) (j : ℕ) : ℕ := ∑ i, α i * ((i : ℕ) + 1) ^ j

theorem weighted_expo (D n : ℕ) (α : Fin n →₀ ℕ) :
    ∑ i, α i * expo D n i = ∑ j ∈ range (2 * D), powerSumNat α j * digitBase D n ^ j := by
  simp only [expo, powerSumNat, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem deg_eq_sum {n : ℕ} (α : Fin n →₀ ℕ) : (α.sum fun _ e => e) = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem powerSumNat_lt {D n : ℕ} (α : Fin n →₀ ℕ) (hα : (α.sum fun _ e => e) ≤ D) {j : ℕ}
    (hj : j < 2 * D) : powerSumNat α j < digitBase D n := by
  rw [digitBase, Nat.lt_succ_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [powerSumNat]
  calc powerSumNat α j = ∑ i, α i * ((i : ℕ) + 1) ^ j := rfl
    _ ≤ ∑ i, α i * n ^ (2 * D) := by
        refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
        calc ((i : ℕ) + 1) ^ j ≤ n ^ j := Nat.pow_le_pow_left i.2 j
          _ ≤ n ^ (2 * D) := Nat.pow_le_pow_right hn hj.le
    _ = (∑ i, α i) * n ^ (2 * D) := by rw [Finset.sum_mul]
    _ ≤ D * n ^ (2 * D) := by
        rw [← deg_eq_sum]
        exact Nat.mul_le_mul_right _ hα

/-- Uniqueness of base-`B` digits. -/
theorem digits_unique {B : ℕ} (hB : 0 < B) :
    ∀ (k : ℕ) (a c : ℕ → ℕ), (∀ j < k, a j < B) → (∀ j < k, c j < B) →
      ∑ j ∈ range k, a j * B ^ j = ∑ j ∈ range k, c j * B ^ j → ∀ j < k, a j = c j := by
  intro k
  induction k with
  | zero => intro a c _ _ _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro a c ha hc h j hj
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have hsplit : ∀ f : ℕ → ℕ, ∑ i ∈ range k, f (i + 1) * B ^ (i + 1) =
        B * ∑ i ∈ range k, f (i + 1) * B ^ i := by
      intro f
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsplit a, hsplit c, pow_zero, mul_one, mul_one] at h
    have h0 : a 0 = c 0 := by
      have := congrArg (· % B) h
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (ha 0 (Nat.succ_pos k)),
        Nat.mod_eq_of_lt (hc 0 (Nat.succ_pos k))] at this
      exact this
    rcases j with _ | j
    · exact h0
    · rw [h0, add_left_inj] at h
      have h' := Nat.eq_of_mul_eq_mul_left hB h
      exact ih (fun i => a (i + 1)) (fun i => c (i + 1))
        (fun i hi => ha (i + 1) (by omega)) (fun i hi => hc (i + 1) (by omega)) h' j (by omega)

theorem card_support_le {n : ℕ} (α : Fin n →₀ ℕ) : #α.support ≤ α.sum fun _ e => e := by
  rw [Finsupp.sum]
  calc #α.support = ∑ _i ∈ α.support, 1 := by simp
    _ ≤ ∑ i ∈ α.support, α i := Finset.sum_le_sum fun i hi => by
        rw [Finsupp.mem_support_iff] at hi
        omega

/-- A multiset of size at most `D` is determined by its power sums of order `< 2D`. -/
theorem eq_of_powerSumNat_eq {D n : ℕ} (α β : Fin n →₀ ℕ) (hα : (α.sum fun _ e => e) ≤ D)
    (hβ : (β.sum fun _ e => e) ≤ D) (h : ∀ j < 2 * D, powerSumNat α j = powerSumNat β j) :
    α = β := by
  classical
  set T := α.support ∪ β.support with hT
  have hTcard : #T ≤ 2 * D := by
    have := Finset.card_union_le α.support β.support
    rw [← hT] at this
    have h1 := card_support_le α
    have h2 := card_support_le β
    omega
  set m := #T
  let e : Fin m ≃ T := T.equivFin.symm
  let f : Fin m → ℤ := fun k => ((e k : Fin n) : ℤ) + 1
  let v : Fin m → ℤ := fun k => (α (e k) : ℤ) - β (e k)
  have hf : Function.Injective f := by
    intro k l hkl
    simp only [f, add_left_inj, Nat.cast_inj] at hkl
    exact e.injective (Subtype.ext (Fin.ext hkl))
  have hout : ∀ i : Fin n, i ∉ T → α i = 0 ∧ β i = 0 := by
    intro i hi
    simp only [hT, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hi
    exact hi
  have hsumT : ∀ (γ : Fin n →₀ ℕ), (∀ i, i ∉ T → γ i = 0) → ∀ j : ℕ,
      ((powerSumNat γ j : ℕ) : ℤ) = ∑ k : Fin m, (γ (e k) : ℤ) * f k ^ j := by
    intro γ hγ j
    rw [powerSumNat, Nat.cast_sum]
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [hγ i hi])]
    rw [← Finset.sum_coe_sort T, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [f]
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro j
    have hj : (j : ℕ) < 2 * D := lt_of_lt_of_le j.2 hTcard
    have hα' := hsumT α (fun i hi => (hout i hi).1) j
    have hβ' := hsumT β (fun i hi => (hout i hi).2) j
    have := h j hj
    simp only [v, sub_mul, Finset.sum_sub_distrib]
    rw [← hα', ← hβ', this, sub_self]
  ext i
  by_cases hi : i ∈ T
  · have := congrFun hv (e.symm ⟨i, hi⟩)
    simp only [v, Equiv.apply_symm_apply, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
    exact this
  · rw [(hout i hi).1, (hout i hi).2]

/-- **Distinct bounded sums.** Sums of at most `D` exponents, with repetition, are distinct for
distinct multisets. -/
theorem expo_injective {D n : ℕ} (α β : Fin n →₀ ℕ) (hα : (α.sum fun _ e => e) ≤ D)
    (hβ : (β.sum fun _ e => e) ≤ D) (h : ∑ i, α i * expo D n i = ∑ i, β i * expo D n i) :
    α = β := by
  rw [weighted_expo, weighted_expo] at h
  apply eq_of_powerSumNat_eq α β hα hβ
  exact digits_unique (Nat.succ_pos _) (2 * D) (powerSumNat α) (powerSumNat β)
    (fun j hj => powerSumNat_lt α hα hj) (fun j hj => powerSumNat_lt β hβ hj) h

end Quant.Large
