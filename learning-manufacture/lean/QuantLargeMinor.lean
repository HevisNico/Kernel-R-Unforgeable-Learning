module

public import Mathlib

/-!
# Formal rank and a largest nonzero minor

This file supplies the linear algebra behind the subsection "Why only two minors matter" of the
note "Quantified derandomization for polynomials and depth-three circuits".

* `exists_minor_det_ne_zero`: a matrix of rank `s` over a field has an `s × s` submatrix with
  nonzero determinant.
* `totalDegree_det_le`: an `s × s` determinant of polynomials of total degree at most `E` has
  total degree at most `s E`.
* `exists_generic_minor`: for a square matrix `K` of polynomials, take a largest minor whose
  determinant `Δ` is a nonzero polynomial (determinant one for size zero), of size `ρ`. Then
  every evaluation `K(x)` has rank at most `ρ`, with equality whenever `Δ(x) ≠ 0`.
-/

@[expose] public section

namespace Quant.Large

open Matrix Finset MvPolynomial

section Minor

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix of rank `s` over a field has an `s × s` submatrix with nonzero determinant. -/
theorem exists_minor_det_ne_zero (M : Matrix m n K) :
    ∃ (f : Fin M.rank → m) (g : Fin M.rank → n), (M.submatrix f g).det ≠ 0 := by
  classical
  -- independent columns
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.col
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hcardκ : Fintype.card κ = M.rank := by
    rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  set M' : Matrix m κ K := M.submatrix id a with hM'
  have hM'col : M'ᵀ.row = M.col ∘ a := by
    funext k i
    simp [M', Matrix.row, Matrix.col]
    rfl
  have hrankM' : M'.rank = Fintype.card κ := by
    rw [← rank_transpose]
    exact LinearIndependent.rank_matrix (by rw [hM'col]; exact hli)
  -- independent rows of `M'`
  obtain ⟨μ, b, hb, hspan2, hli2⟩ := exists_linearIndependent' K M'.row
  have : Finite μ := Finite.of_injective b hb
  let : Fintype μ := Fintype.ofFinite μ
  have hcardμ : Fintype.card μ = M.rank := by
    rw [← hcardκ, ← hrankM', rank_eq_finrank_span_row, ← hspan2, finrank_span_eq_card hli2]
  let e1 : Fin M.rank ≃ μ := (Fintype.equivFinOfCardEq hcardμ).symm
  let e2 : Fin M.rank ≃ κ := (Fintype.equivFinOfCardEq hcardκ).symm
  set N : Matrix (Fin M.rank) (Fin M.rank) K := M.submatrix (b ∘ e1) (a ∘ e2) with hN
  have hNrow : N.row = (LinearEquiv.funCongrLeft K K e2) ∘ (M'.row ∘ b) ∘ e1 := by
    funext i j
    simp [N, M', Matrix.row, LinearEquiv.funCongrLeft_apply]
    rfl
  have hli3 : LinearIndependent K N.row := by
    rw [hNrow]
    exact ((hli2.comp e1 e1.injective).map' _ (LinearEquiv.ker _))
  refine ⟨b ∘ e1, a ∘ e2, ?_⟩
  have hunit : IsUnit N := linearIndependent_row_iff_isUnit.mp hli3
  exact ((Matrix.isUnit_iff_isUnit_det N).mp hunit).ne_zero

end Minor

section Degree

variable {F : Type*} [Field F] {σ : Type*}

/-- An `s × s` determinant of polynomials of total degree at most `E` has total degree at most
`s E`. -/
theorem totalDegree_det_le {s : ℕ} (N : Matrix (Fin s) (Fin s) (MvPolynomial σ F)) (E : ℕ)
    (hE : ∀ i j, (N i j).totalDegree ≤ E) : N.det.totalDegree ≤ s * E := by
  rw [det_apply]
  refine totalDegree_finsetSum_le fun p _ => ?_
  have hprod : (∏ i, N (p i) i).totalDegree ≤ s * E := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (N (p i) i).totalDegree ≤ ∑ _i : Fin s, E := Finset.sum_le_sum fun i _ => hE _ _
      _ = s * E := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
  · rw [h, one_smul]
    exact hprod
  · rw [h, Units.neg_smul, one_smul, totalDegree_neg]
    exact hprod

end Degree

section Generic

variable {F : Type*} [Field F] {n : ℕ}

/-- The predicate "some `s × s` minor of `K` is a nonzero polynomial". -/
def HasMinor {L : ℕ} (K : Matrix (Fin L) (Fin L) (MvPolynomial (Fin n) F)) (s : ℕ) : Prop :=
  ∃ f g : Fin s → Fin L, (K.submatrix f g).det ≠ 0

theorem hasMinor_zero {L : ℕ} (K : Matrix (Fin L) (Fin L) (MvPolynomial (Fin n) F)) :
    HasMinor K 0 :=
  ⟨Fin.elim0, Fin.elim0, by simp⟩

/-- **Formal rank.** For a square matrix of polynomials of total degree at most `E`, a largest
nonzero minor `Δ` (determinant one for size zero), of size `ρ`, is a nonzero polynomial of total
degree at most `L E`. Every evaluation has rank at most `ρ`, with equality where `Δ` does not
vanish. -/
theorem exists_generic_minor {L : ℕ} (K : Matrix (Fin L) (Fin L) (MvPolynomial (Fin n) F))
    (E : ℕ) (hE : ∀ i j, (K i j).totalDegree ≤ E) :
    ∃ (ρ : ℕ) (Δ : MvPolynomial (Fin n) F), Δ ≠ 0 ∧ Δ.totalDegree ≤ L * E ∧
      ∀ x : Fin n → F, (K.map (eval x)).rank ≤ ρ ∧
        (eval x Δ ≠ 0 → (K.map (eval x)).rank = ρ) := by
  classical
  set ρ := Nat.findGreatest (HasMinor K) L with hρ
  have hρspec : HasMinor K ρ := Nat.findGreatest_spec (Nat.zero_le L) (hasMinor_zero K)
  have hρL : ρ ≤ L := Nat.findGreatest_le L
  obtain ⟨f₀, g₀, hΔ⟩ := hρspec
  have hmap : ∀ (x : Fin n → F) {s : ℕ} (f g : Fin s → Fin L),
      eval x (K.submatrix f g).det = ((K.map (eval x)).submatrix f g).det := by
    intro x s f g
    rw [RingHom.map_det]
    rfl
  have hupper : ∀ x : Fin n → F, (K.map (eval x)).rank ≤ ρ := by
    intro x
    obtain ⟨f, g, hfg⟩ := exists_minor_det_ne_zero (K.map (eval x))
    have hle : (K.map (eval x)).rank ≤ L := by
      simpa using rank_le_card_width (K.map (eval x))
    refine Nat.le_findGreatest hle ⟨f, g, fun h0 => hfg ?_⟩
    rw [← hmap, h0, map_zero]
  refine ⟨ρ, _, hΔ, ?_, fun x => ⟨hupper x, fun hx => le_antisymm (hupper x) ?_⟩⟩
  · refine (totalDegree_det_le _ E fun i j => hE _ _).trans ?_
    exact Nat.mul_le_mul_right E hρL
  · rw [hmap] at hx
    have h1 : ((K.map (eval x)).submatrix f₀ g₀).rank = ρ := by
      rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))]
      simp
    rw [← h1]
    exact rank_submatrix_le _ _ _

end Generic

end Quant.Large
