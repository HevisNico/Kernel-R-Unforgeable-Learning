module

public import Mathlib

/-!
# Detecting the origin with two Hankel ranks

This file formalizes the linear algebra of the subsection "Detecting the origin" of the note
"Quantified derandomization for polynomials and depth-three circuits".

For weights `c : T → F` supported on at most `L` points, on which the nodes `z : T → F` are
distinct, the `L × L` Hankel matrix of shifted moments
`K_e = (∑_t z_t ^ (i + j + e) c_t)_{i,j < L}` factors as `V diag(c_t z_t ^ e) Vᵀ` with a
Vandermonde matrix `V` of full column rank, so its rank is the number of nonzero diagonal
entries (`rank_momentMatrix`). Passing from `e = 0` to `e = 1` removes exactly the node at zero
(`rank_drop`), which gives equation `(rankdrop)` of the note.
-/

@[expose] public section

namespace Quant.Large

open Matrix Finset

variable {F : Type*} [Field F] {T : Type*} [Fintype T]

/-- The `L × L` Hankel matrix of the shifted moments `∑_t z_t ^ (i + j + e) c_t`. -/
def momentMatrix (L e : ℕ) (z c : T → F) : Matrix (Fin L) (Fin L) F :=
  Matrix.of fun i j => ∑ t, z t ^ ((i : ℕ) + j + e) * c t

section Factor

variable {m : ℕ} (u w : Fin m → F)

/-- The Vandermonde factor `(u_k ^ i)_{i < L, k < m}`. -/
def vandRows (L : ℕ) : Matrix (Fin L) (Fin m) F := Matrix.of fun i k => u k ^ (i : ℕ)

theorem vandRows_mul_diagonal_mul (L : ℕ) (i j : Fin L) :
    (vandRows u L * diagonal w * (vandRows u L)ᵀ) i j =
      ∑ k, u k ^ (i : ℕ) * w k * u k ^ (j : ℕ) := by
  simp [vandRows, Matrix.mul_apply, diagonal]

/-- If the nodes are distinct and `m ≤ L`, the factorization `V diag(w) Vᵀ` has the rank of the
diagonal. -/
theorem rank_vand_diag [DecidableEq F] {L : ℕ} (hm : m ≤ L) (hu : Function.Injective u) :
    (vandRows u L * diagonal w * (vandRows u L)ᵀ).rank = Fintype.card {k // w k ≠ 0} := by
  rw [← rank_diagonal]
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · set ι : Fin m → Fin L := Fin.castLE hm
    set V' : Matrix (Fin m) (Fin m) F := (vandRows u L).submatrix ι id
    have hV' : V' = (vandermonde u)ᵀ := by
      ext i k
      simp [V', vandRows, vandermonde, ι]
    have hdet : IsUnit V'.det := by
      rw [hV', det_transpose, isUnit_iff_ne_zero, det_vandermonde_ne_zero_iff]
      exact hu
    have hdet' : IsUnit V'ᵀ.det := by rwa [det_transpose]
    have hsub : (vandRows u L * diagonal w * (vandRows u L)ᵀ).submatrix ι ι =
        V' * diagonal w * V'ᵀ := by
      ext i j
      rw [submatrix_apply, vandRows_mul_diagonal_mul]
      simp [V', vandRows, Matrix.mul_apply, diagonal]
    calc (diagonal w).rank = (V' * diagonal w * V'ᵀ).rank := by
          rw [rank_mul_eq_left_of_isUnit_det _ _ hdet', rank_mul_eq_right_of_isUnit_det _ _ hdet]
      _ = ((vandRows u L * diagonal w * (vandRows u L)ᵀ).submatrix ι ι).rank := by rw [hsub]
      _ ≤ _ := rank_submatrix_le _ _ _

end Factor

/-- **Hankel rank.** If the weights `c` are supported on at most `L` points on which the nodes
`z` are distinct, the shifted moment matrix `K_e` has rank equal to the number of `t` with
`c_t z_t ^ e ≠ 0`. -/
theorem rank_momentMatrix [DecidableEq F] (L e : ℕ) (z c : T → F)
    (hB : #{t | c t ≠ 0} ≤ L) (hz : Set.InjOn z {t | c t ≠ 0}) :
    (momentMatrix L e z c).rank = #{t | c t * z t ^ e ≠ 0} := by
  set B : Finset T := {t | c t ≠ 0} with hBdef
  set m := B.card
  let φ : Fin m ≃ B := B.equivFin.symm
  let u : Fin m → F := fun k => z (φ k)
  let w : Fin m → F := fun k => c (φ k) * z (φ k) ^ e
  have hu : Function.Injective u := by
    intro k l hkl
    have hk := (φ k).2
    have hl := (φ l).2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
    exact φ.injective (Subtype.ext (hz hk hl hkl))
  have hK : momentMatrix L e z c = vandRows u L * diagonal w * (vandRows u L)ᵀ := by
    ext i j
    rw [vandRows_mul_diagonal_mul, momentMatrix, of_apply]
    rw [← Finset.sum_filter_ne_zero]
    have : ∀ t, z t ^ ((i : ℕ) + j + e) * c t ≠ 0 → t ∈ B := by
      intro t ht
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h0
      exact ht (by rw [h0, mul_zero])
    rw [Finset.sum_subset (s₁ := {t | z t ^ ((i : ℕ) + j + e) * c t ≠ 0}) (s₂ := B)
      (fun t ht => this t (by simpa using ht)) (fun t _ ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ht
        exact ht)]
    rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [u, w]
    ring
  rw [hK, rank_vand_diag u w hB hu]
  rw [Fintype.card_subtype]
  have hsupp : #{t | c t * z t ^ e ≠ 0} = #(B.filter fun t => c t * z t ^ e ≠ 0) := by
    congr 1
    ext t
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun h0 => h (by rw [h0, zero_mul]), h⟩
    · exact fun h => h.2
  rw [hsupp, ← Finset.card_map (φ.toEmbedding.trans (Function.Embedding.subtype _))]
  congr 1
  ext t
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.subtype_apply, w]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(φ k).2, hk⟩
  · rintro ⟨htB, ht⟩
    refine ⟨φ.symm ⟨t, htB⟩, ?_, ?_⟩ <;> simp [ht]

/-- **Equation (rankdrop).** If moreover `z t₀ = 0` and the nodes stay distinct after adding
`t₀`, then `rk K_0 = rk K_1 + [c t₀ ≠ 0]`. -/
theorem rank_drop [DecidableEq F] [DecidableEq T] (L : ℕ) (z c : T → F) (t₀ : T) (hz0 : z t₀ = 0)
    (hB : #{t | c t ≠ 0} ≤ L) (hz : Set.InjOn z ({t | c t ≠ 0} ∪ {t₀})) :
    (momentMatrix L 0 z c).rank =
      (momentMatrix L 1 z c).rank + if c t₀ ≠ 0 then 1 else 0 := by
  have hz' : Set.InjOn z {t | c t ≠ 0} := hz.mono Set.subset_union_left
  rw [rank_momentMatrix L 0 z c hB hz', rank_momentMatrix L 1 z c hB hz']
  simp only [pow_zero, mul_one, pow_one]
  have hsub : ({t | c t * z t ≠ 0} : Finset T) = ({t | c t ≠ 0} : Finset T).erase t₀ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      mul_eq_zero, not_or]
    constructor
    · rintro ⟨hc, hzt⟩
      exact ⟨fun h => hzt (h ▸ hz0), hc⟩
    · rintro ⟨ht, hc⟩
      refine ⟨hc, fun hzt => ht ?_⟩
      exact hz (Or.inl hc) (Or.inr rfl) (hzt.trans hz0.symm)
  rw [hsub]
  split_ifs with h
  · rw [Finset.card_erase_add_one (by simpa using h)]
  · rw [Finset.erase_eq_of_notMem (by simpa using h), add_zero]

/-! ### The example in characteristic three

Two projected nodes `0, 1` with weights `1, 2` over `𝔽₃`: the moments start with `0, 2, 2, 2`,
the zeroth moment (the plain sum of the values) vanishes, and the two `2 × 2` Hankel matrices have
ranks two and one. -/

theorem charThree_example :
    (∑ t, (![1, 2] : Fin 2 → ZMod 3) t = 0) ∧
    momentMatrix 2 0 (![0, 1] : Fin 2 → ZMod 3) ![1, 2] = !![0, 2; 2, 2] ∧
    momentMatrix 2 1 (![0, 1] : Fin 2 → ZMod 3) ![1, 2] = !![2, 2; 2, 2] ∧
    (momentMatrix 2 0 (![0, 1] : Fin 2 → ZMod 3) ![1, 2]).rank = 2 ∧
    (momentMatrix 2 1 (![0, 1] : Fin 2 → ZMod 3) ![1, 2]).rank = 1 := by
  have hinj : Set.InjOn (![0, 1] : Fin 2 → ZMod 3) {t | (![1, 2] : Fin 2 → ZMod 3) t ≠ 0} := by
    intro a _ b _ h
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [rank_momentMatrix 2 0 _ _ (by decide) hinj]
    decide
  · rw [rank_momentMatrix 2 1 _ _ (by decide) hinj]
    decide

end Quant.Large
