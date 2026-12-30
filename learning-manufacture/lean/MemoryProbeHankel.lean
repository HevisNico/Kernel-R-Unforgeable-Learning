import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Finite stopping and extraction of the atom at one

Theorem 7, page 28 of *When can one network certify a memory law for all networks?*.
The input is the shifted positive atomic representation of the path data
`b (j + 2)`. Only atoms of strictly positive shifted weight are counted.
The proof starts after the spectral reduction, and the optional identification
with a limit assumes convergence of the path data.

`block b n` has side length `n`, so the paper's `H_l` is `block b (l + 1)`.
The stopping test uses the first singular block. The preceding block gives
the desired mass by an attained minimum over normalized coefficient vectors.
-/

namespace MemoryProbe.Hankel

noncomputable section

open Finset Matrix Filter Topology

/-- Distinct atoms of the shifted sequence, including the point one.
The argument works for real support without any interval restriction. -/
structure Atoms (b : ℕ → ℝ) (d : ℕ) where
  point : Fin d → ℝ
  weight : Fin d → ℝ
  distinct : Function.Injective point
  positive : ∀ i, 0 < weight i
  moment : ∀ j : ℕ, b (j + 2) = ∑ i, weight i * point i ^ j
  unitIndex : Fin d
  unitPoint : point unitIndex = 1

/-- Hankel block of side length `n`, starting from the data at length two. -/
def block (b : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => b (i.val + j.val + 2)

/-- Values of the observable quadratic form on polynomials equal to one at one. -/
def normalizedValues (b : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {u | ∃ v : Fin n → ℝ, ∑ i, v i = 1 ∧ v ⬝ᵥ block b n *ᵥ v = u}

variable {b : ℕ → ℝ} {d n : ℕ}

namespace Atoms

variable (a : Atoms b d)

/-- Rectangular evaluation matrix on the atoms. -/
private def evals (n : ℕ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j => a.point i ^ j.val

private theorem gram (n : ℕ) :
    block b n = (a.evals n)ᵀ * diagonal a.weight * a.evals n := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [block, Matrix.of_apply, a.moment, Matrix.mul_diagonal,
    Matrix.transpose_apply, evals, pow_add]
  exact sum_congr rfl fun _ _ => by ac_rfl

/-- A quadratic form value equals the weighted sum of squared evaluations. -/
private theorem quadratic (v : Fin n → ℝ) :
    v ⬝ᵥ block b n *ᵥ v = ∑ i, a.weight i * ((a.evals n *ᵥ v) i) ^ 2 := by
  rw [a.gram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, sq]
  ac_rfl

include a in
/-- A square Hankel block is singular exactly when its side length
exceeds the number of atoms. -/
theorem singular_iff (n : ℕ) : (block b n).det = 0 ↔ d < n := by
  constructor
  · intro hs
    by_contra! h
    obtain ⟨v, hne, hv⟩ := exists_mulVec_eq_zero_iff.mpr hs
    have hz := (a.quadratic v).symm
    rw [hv, dotProduct_zero] at hz
    have he := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (a.positive i).le (sq_nonneg _))).mp hz
    apply hne
    apply eq_zero_of_forall_index_sum_pow_mul_eq_zero (a.distinct.comp (Fin.castLE_injective h))
    intro j
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (he (Fin.castLE h j) (mem_univ _))).resolve_left
      (a.positive _).ne')
  · intro h
    by_contra hn
    have hr := rank_of_det_ne_zero hn
    rw [a.gram, Fintype.card_fin] at hr
    exact h.not_ge (hr.symm.le.trans ((rank_mul_le_left _ _).trans (rank_le_width _)))

include a in
/-- With indexing from zero, the paper's first singular index is `d`. -/
theorem first_singular : IsLeast {l : ℕ | (block b (l + 1)).det = 0} d := by
  refine ⟨(a.singular_iff _).mpr (Nat.lt_succ_self _), ?_⟩
  exact fun l hl => Nat.le_of_lt_succ ((a.singular_iff _).mp hl)

private theorem at_one (v : Fin n → ℝ) : (a.evals n *ᵥ v) a.unitIndex = ∑ j, v j := by
  simp [mulVec, dotProduct, evals, a.unitPoint]

/-- The inverse Vandermonde problem gives the coefficients of a polynomial
that equals one at the unit atom and vanishes on all the other atoms. -/
private theorem isolate :
    ∃ v : Fin d → ℝ, ∑ j, v j = 1 ∧ a.evals d *ᵥ v = Pi.single a.unitIndex 1 := by
  have hinv : IsUnit (vandermonde a.point) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (det_vandermonde_ne_zero_iff.mpr a.distinct))
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr hinv (Pi.single a.unitIndex 1)
  change a.evals d *ᵥ v = Pi.single a.unitIndex 1 at hv
  refine ⟨v, ?_, hv⟩
  rw [← a.at_one, hv, Pi.single_eq_same]

/-- The mass at one is the minimum over the normalized vectors in the
last nonsingular block, of side length `d`. -/
theorem mass_minimum : IsLeast (normalizedValues b d) (a.weight a.unitIndex) := by
  constructor
  · obtain ⟨v, hv, he⟩ := a.isolate
    refine ⟨v, hv, ?_⟩
    rw [a.quadratic, he, sum_eq_single a.unitIndex]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  · rintro _ ⟨v, hv, rfl⟩
    rw [a.quadratic]
    have h := single_le_sum (f := fun i => a.weight i * ((a.evals d *ᵥ v) i) ^ 2)
      (fun i _ => mul_nonneg (a.positive i).le (sq_nonneg _)) (mem_univ a.unitIndex)
    simpa only [a.at_one, hv, one_pow, mul_one] using h

/-- The interpolating coefficients isolate the unit mass even when all
the moments are shifted by the same number of steps. -/
private theorem shifted_identity (v : Fin d → ℝ)
    (he : a.evals d *ᵥ v = Pi.single a.unitIndex 1) (k : ℕ) :
    ∑ j : Fin d, b (k + j.val + 2) * v j = a.weight a.unitIndex := by
  calc
    _ = ∑ i, a.weight i * a.point i ^ k * (a.evals d *ᵥ v) i := by
      simp only [a.moment, pow_add, sum_mul, mulVec, dotProduct, evals, Matrix.of_apply, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
    _ = _ := by
      rw [he, sum_eq_single a.unitIndex]
      · simp [a.unitPoint]
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp

/-- If the path data converge, the limit equals the recovered mass.
This uses a finite linear combination of shifts and includes negative atoms. -/
theorem mass_eq_limit {r : ℝ} (hb : Tendsto b atTop (𝓝 r)) : a.weight a.unitIndex = r := by
  obtain ⟨v, hv, he⟩ := a.isolate
  have ht : Tendsto (fun k : ℕ => ∑ j : Fin d, b (k + j.val + 2) * v j)
      atTop (𝓝 (∑ j, r * v j)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    exact ((tendsto_add_atTop_iff_nat j.val).mpr
      ((tendsto_add_atTop_iff_nat 2).mpr hb)).mul_const (v j)
  simp only [a.shifted_identity v he, ← mul_sum, hv, mul_one] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

include a in
/-- Page 28 stopping and extraction formulas in terms of the observed data. -/
theorem extraction {r : ℝ} (hb : Tendsto b atTop (𝓝 r)) :
    IsLeast {l : ℕ | (block b (l + 1)).det = 0} d ∧ IsLeast (normalizedValues b d) r :=
  ⟨a.first_singular, a.mass_eq_limit hb ▸ a.mass_minimum⟩

/-- No prior bound on the number of atoms is needed. A second representation
agreeing on lengths two through `2*d + 2` has the same stopping index and mass. -/
theorem same_prefix {b' : ℕ → ℝ} {d' : ℕ} (a' : Atoms b' d')
    (h : ∀ j : ℕ, j ≤ 2 * d → b (j + 2) = b' (j + 2)) :
    d = d' ∧ a.weight a.unitIndex = a'.weight a'.unitIndex := by
  have he (m : ℕ) (hm : m ≤ d + 1) : block b m = block b' m := by
    ext i j
    exact h (i.val + j.val) (by omega)
  have hl : d' ≤ d := by
    apply a'.first_singular.2
    change (block b' (d + 1)).det = 0
    rw [← he _ le_rfl]
    exact a.first_singular.1
  have hd : d = d' := by
    apply le_antisymm _ hl
    apply a.first_singular.2
    change (block b (d' + 1)).det = 0
    rw [he _ (by omega)]
    exact a'.first_singular.1
  have hv : normalizedValues b d = normalizedValues b' d' := by
    rw [← hd, normalizedValues, normalizedValues, he d (by omega)]
  have hm := a.mass_minimum
  rw [hv] at hm
  exact ⟨hd, hm.unique a'.mass_minimum⟩

end Atoms

end

end MemoryProbe.Hankel
