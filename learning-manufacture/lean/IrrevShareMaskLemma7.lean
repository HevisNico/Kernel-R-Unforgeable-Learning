import IrrevMatrixNoise

/-!
# Lemma 7: a dense mask whose small row sets are independent

"When does shared randomness change what a graph can hide?", section "Paths with a strict limit
on every draw":

> **Lemma 7.** For integers `m ≥ t ≥ 1` and `d` with `∑_{j=1}^t C(m, j) < 2^d`, there is an `m`
> by `d` binary matrix `A` for which any `t` coordinates of `AU` are independent fair bits when
> `U` is uniform on `𝔽₂^d`.
>
> **Proof.** Choose all entries independently and uniformly. Each specified nonempty row sum
> vanishes over `𝔽₂` with probability `2^{-d}`. A union bound gives a matrix in which every set
> of at most `t` rows has full row rank, as required.

The dense counterpart of the sparse Lemma 5 of the base paper (`Irrev.Matrix.exists_rows_
independent`). Rows form a finite type `ι` (`m = |ι|`), columns a finite type `β` (`d = |β|`);
the uniform law on matrices is the counting measure on `Matrix ι β (ZMod 2)`.

## Definitions
* `rowSum S`: the sum of the rows of `S`, an additive map on matrices.

## Main results
* `card_rowSum_eq_zero_mul`: a fixed nonempty set of rows sums to zero for exactly a `2^{-d}`
  fraction of the matrices.
* `exists_rowsIndependent` (**Lemma 7**): if `∑_{j=1}^t C(m, j) < 2^d`, some matrix has every set
  of at most `t` rows linearly independent (`Irrev.Matrix.RowsIndependent t A`); the hypothesis
  `m ≥ t ≥ 1` of the paper is not needed.
* `exists_kWiseUniform`: then any `t` coordinates of `AU ⊕ E` are independent fair bits, for
  uniform `U` and independent flips `E` of any rate (`p = 0`: the word `AU` itself).
* `sum_choose_le`: `∑_{j=1}^t C(m, j) ≤ (m/t)^t e^t` for `1 ≤ t ≤ m`, and
  `sum_choose_lt_two_pow`: for `m = c t` and `log₂(e c) < L` the sum is below `2^{L t}`
  ("Lemma 7 applies because `∑_{j=1}^t C(m, j) ≤ c^t (1 + 1/c)^m ≤ (ec)^t`").
-/

open Finset

namespace Irrev.Share.Mask

open Irrev.Matrix

section Lemma7

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- The sum of the rows of `S`, as an additive map on matrices (written as row families). -/
def rowSum (S : Finset ι) : (ι → β → ZMod 2) →+ (β → ZMod 2) where
  toFun A := ∑ i ∈ S, A i
  map_zero' := by simp
  map_add' A B := by simp [sum_add_distrib]

omit [Fintype ι] [Fintype β] [DecidableEq β] in
theorem rowSum_surjective {S : Finset ι} (hS : S.Nonempty) :
    Function.Surjective (rowSum (β := β) S) := by
  obtain ⟨i₀, hi₀⟩ := hS
  intro v
  refine ⟨fun i => if i = i₀ then v else 0, ?_⟩
  simp [rowSum, hi₀]

/-- **Column independence.** A fixed nonempty set of rows sums to zero for exactly a `2^{-d}`
fraction of the matrices. -/
theorem card_rowSum_eq_zero_mul {S : Finset ι} (hS : S.Nonempty) :
    #{A : ι → β → ZMod 2 | ∑ i ∈ S, A i = 0} * 2 ^ Fintype.card β =
      Fintype.card (ι → β → ZMod 2) := by
  have h := card_fiber_mul_card (rowSum (β := β) S) (rowSum_surjective hS) 0
  rw [Fintype.card_fun, ZMod.card] at h
  exact h

/-- The nonempty sets of at most `t` rows. -/
def smallSets (t : ℕ) : Finset (Finset ι) := {S | S.Nonempty ∧ #S ≤ t}

theorem card_smallSets_le (t : ℕ) :
    #(smallSets (ι := ι) t) ≤ ∑ j ∈ Icc 1 t, (Fintype.card ι).choose j := by
  have hsub : smallSets (ι := ι) t ⊆
      (Icc 1 t).biUnion fun j => powersetCard j (univ : Finset ι) := by
    intro S hS
    simp only [smallSets, mem_filter, mem_univ, true_and] at hS
    simp only [mem_biUnion, mem_Icc, mem_powersetCard, subset_univ, true_and]
    exact ⟨#S, ⟨card_pos.2 hS.1, hS.2⟩, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  refine sum_congr rfl fun j _ => ?_
  rw [card_powersetCard, card_univ]

/-- **Lemma 7.** If `∑_{j=1}^t C(m, j) < 2^d`, some `m × d` binary matrix has every set of at
most `t` rows linearly independent over `𝔽₂`. -/
theorem exists_rowsIndependent {t : ℕ}
    (h : ∑ j ∈ Icc 1 t, (Fintype.card ι).choose j < 2 ^ Fintype.card β) :
    ∃ A : Matrix ι β (ZMod 2), RowsIndependent t A := by
  set N := Fintype.card (ι → β → ZMod 2)
  let bad : Finset (ι → β → ZMod 2) :=
    (smallSets (ι := ι) t).biUnion fun S => {A | ∑ i ∈ S, A i = 0}
  have hbad : #bad * 2 ^ Fintype.card β < N * 2 ^ Fintype.card β := by
    have h1 : #bad * 2 ^ Fintype.card β ≤ #(smallSets (ι := ι) t) * N := by
      calc #bad * 2 ^ Fintype.card β
          ≤ (∑ S ∈ smallSets (ι := ι) t,
              #{A : ι → β → ZMod 2 | ∑ i ∈ S, A i = 0}) * 2 ^ Fintype.card β :=
            Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ S ∈ smallSets (ι := ι) t, N := by
            rw [sum_mul]
            refine sum_congr rfl fun S hS => ?_
            simp only [smallSets, mem_filter, mem_univ, true_and] at hS
            exact card_rowSum_eq_zero_mul hS.1
        _ = #(smallSets (ι := ι) t) * N := by rw [sum_const, smul_eq_mul]
    have hN : 0 < N := Fintype.card_pos
    calc #bad * 2 ^ Fintype.card β ≤ #(smallSets (ι := ι) t) * N := h1
      _ < 2 ^ Fintype.card β * N :=
          Nat.mul_lt_mul_of_pos_right ((card_smallSets_le t).trans_lt h) hN
      _ = N * 2 ^ Fintype.card β := mul_comm _ _
  have hlt : #bad < #(univ : Finset (ι → β → ZMod 2)) := by
    rw [card_univ]
    exact Nat.lt_of_mul_lt_mul_right hbad
  obtain ⟨A, -, hA⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨Matrix.of A, fun S hS => linearIndependent_of_sum_ne_zero A S fun P hPS hPne h0 =>
    hA ?_⟩
  simp only [bad, mem_biUnion, smallSets, mem_filter, mem_univ, true_and]
  exact ⟨P, ⟨hPne, (card_le_card hPS).trans hS⟩, h0⟩

/-- **Lemma 7, as stated.** Under `∑_{j=1}^t C(m, j) < 2^d` some matrix `A` makes any `t`
coordinates of `AU ⊕ E` independent fair bits, for `U` uniform on `𝔽₂^d` and independent flips
`E` of any rate `p` (with `p = 0`, the word `AU` itself). -/
theorem exists_kWiseUniform {t : ℕ}
    (h : ∑ j ∈ Icc 1 t, (Fintype.card ι).choose j < 2 ^ Fintype.card β) :
    ∃ A : Matrix ι β (ZMod 2), RowsIndependent t A ∧
      ∀ p : ℝ, KWiseUniform t (noiseLaw A (bernProd p)) := by
  obtain ⟨A, hA⟩ := exists_rowsIndependent h
  exact ⟨A, hA, noiseLaw_bernProd_kWiseUniform hA⟩

end Lemma7

/-! ### The binomial sum -/

/-- `∑_{j=1}^t C(m, j) ≤ (m/t)^t e^t` for `1 ≤ t ≤ m`. -/
theorem sum_choose_le {m t : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) :
    (∑ j ∈ Icc 1 t, (m.choose j : ℝ)) ≤ ((m : ℝ) / t) ^ t * Real.exp t := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hr : (1 : ℝ) ≤ (m : ℝ) / t := by
    rw [le_div_iff₀ htR, one_mul]
    exact_mod_cast htm
  have hterm : ∀ j ∈ Icc 1 t, (m.choose j : ℝ) ≤
      ((m : ℝ) / t) ^ t * ((t : ℝ) ^ j / j.factorial) := by
    intro j hj
    have hjt : j ≤ t := (mem_Icc.1 hj).2
    calc (m.choose j : ℝ) ≤ (m : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j m
      _ = ((m : ℝ) / t) ^ j * ((t : ℝ) ^ j / j.factorial) := by
          rw [div_pow]
          field_simp
      _ ≤ ((m : ℝ) / t) ^ t * ((t : ℝ) ^ j / j.factorial) := by
          gcongr
  calc (∑ j ∈ Icc 1 t, (m.choose j : ℝ))
      ≤ ∑ j ∈ Icc 1 t, ((m : ℝ) / t) ^ t * ((t : ℝ) ^ j / j.factorial) := sum_le_sum hterm
    _ = ((m : ℝ) / t) ^ t * ∑ j ∈ Icc 1 t, (t : ℝ) ^ j / j.factorial := by rw [mul_sum]
    _ ≤ ((m : ℝ) / t) ^ t * ∑ j ∈ range (t + 1), (t : ℝ) ^ j / j.factorial := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
        · intro j hj
          simp only [mem_Icc] at hj
          simp only [mem_range]
          omega
        · intro j _ _
          positivity
    _ ≤ ((m : ℝ) / t) ^ t * Real.exp t := by
        gcongr
        exact Real.sum_le_exp_of_nonneg htR.le _

/-- **Lemma 7 applies.** For `m = c t` with `t ≥ 1`, `c ≥ 1` and `log₂(e c) < L`,
`∑_{j=1}^t C(m, j) ≤ (e c)^t < 2^{L t}`. -/
theorem sum_choose_lt_two_pow {c t L : ℕ} (hc : 1 ≤ c) (ht : 1 ≤ t)
    (hL : Real.logb 2 (Real.exp 1 * c) < L) :
    ∑ j ∈ Icc 1 t, (c * t).choose j < 2 ^ (L * t) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hle := sum_choose_le (m := c * t) ht (Nat.le_mul_of_pos_left t hc)
  have hct : ((c * t : ℕ) : ℝ) / t = c := by
    push_cast
    field_simp
  rw [hct] at hle
  have hec : Real.exp 1 * c < 2 ^ L := by
    have h2 : (0 : ℝ) < Real.exp 1 * c := by positivity
    have := (Real.logb_lt_iff_lt_rpow one_lt_two h2).1 hL
    rwa [Real.rpow_natCast] at this
  have hpow : ((c : ℝ) ^ t * Real.exp t) < (2 : ℝ) ^ (L * t) := by
    have hexp : Real.exp t = Real.exp 1 ^ t := by
      rw [← Real.exp_one_pow]
    rw [hexp, ← mul_pow, mul_comm (c : ℝ), pow_mul]
    exact pow_lt_pow_left₀ hec (by positivity) (by omega)
  have hR : ((∑ j ∈ Icc 1 t, (c * t).choose j : ℕ) : ℝ) < ((2 ^ (L * t) : ℕ) : ℝ) := by
    push_cast
    exact hle.trans_lt hpow
  exact_mod_cast hR

/-- Non-vacuity: for every `t ≥ 1`, Lemma 7 gives a `2t × 5t` matrix whose sets of at most `t`
rows are independent (`c = 2`, `L = 5 > log₂(2e)`). -/
example {t : ℕ} (ht : 1 ≤ t) :
    ∃ A : Matrix (Fin (2 * t)) (Fin (5 * t)) (ZMod 2), RowsIndependent t A := by
  refine exists_rowsIndependent ?_
  simp only [Fintype.card_fin]
  refine sum_choose_lt_two_pow (by norm_num) ht ?_
  rw [Real.logb_lt_iff_lt_rpow one_lt_two (by positivity)]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  push_cast
  norm_num
  nlinarith

end Irrev.Share.Mask
