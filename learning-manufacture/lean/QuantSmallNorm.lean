module

public import QuantSmallHit
public import QuantSmallFlat
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The range of the seed claim: a lower bound via the field norm

Section "A single list for rare zeros", paragraph "The range of the seed claim". For
`1 ≤ d ≤ n`, any `n - d + 1` points lie in a flat of codimension `d`. Combining `d` independent
affine equations defining it into one element of `F_{q^d}` using a basis, its field norm (the
determinant of multiplication) is a polynomial over `F` of degree at most `d` vanishing exactly
on the flat, of density `q^{-d}`. Hence a hitting set for Corollary `hit` needs at least
`n - d + 2` points. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset
open scoped BigOperators Classical

universe u

variable {F : Type u} [Field F] [Fintype F]

omit [Fintype F] in
/-- A determinant of a matrix with entries of degree at most one has degree at most its size. -/
theorem isPolyFn_det {σ ι : Type*} [Fintype ι] [DecidableEq ι] {M : (σ → F) → Matrix ι ι F}
    (hM : ∀ a b, IsPolyFn 1 fun x => M x a b) :
    IsPolyFn (Fintype.card ι) fun x => (M x).det := by
  simp only [Matrix.det_apply']
  refine IsPolyFn.sum _ fun σ _ => IsPolyFn.const_mul _ ?_
  have := IsPolyFn.prod (F := F) (Finset.univ : Finset ι) (g := fun i x => M x (σ i) i)
    (d := fun _ => 1) (fun i _ => hM _ _)
  simpa using this

/-- **The norm polynomial.** For `1 ≤ d ≤ n` and any `n - d + 1` points, there is a polynomial
function of degree at most `d` vanishing at all of them, whose zero set is a flat of density
exactly `q^{-d}` (so it is nonzero and its zeros are as rare as Corollary `hit` allows with
`C = 1`). -/
theorem exists_norm_poly {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (p : Fin (n - d + 1) → Fin n → F) :
    ∃ f : (Fin n → F) → F, IsPolyFn d f ∧ (∀ j, f (p j) = 0) ∧
      probU {x | f x = 0} = 1 / (Fintype.card F : ℝ) ^ d ∧ ∃ x, f x ≠ 0 := by
  -- the directions spanned by the points
  set W : Submodule F (Fin n → F) :=
    Submodule.span F (Set.range fun j : Fin (n - d) => p j.succ - p 0) with hW
  have hWdim : Module.finrank F W ≤ n - d := by
    have := finrank_range_le_card (R := F) (fun j : Fin (n - d) => p j.succ - p 0)
    rwa [Fintype.card_fin] at this
  have hQdim : d ≤ Module.finrank F ((Fin n → F) ⧸ W) := by
    have := W.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at this
    omega
  set e := Module.finBasis F ((Fin n → F) ⧸ W)
  -- `d` independent equations vanishing on the directions
  set Φ : (Fin n → F) →ₗ[F] (Fin d → F) :=
    LinearMap.pi fun j => (e.coord (Fin.castLE hQdim j)).comp W.mkQ with hΦ
  have hΦsurj : Function.Surjective Φ := by
    intro t
    obtain ⟨x, hx⟩ := W.mkQ_surjective
      (e.equivFun.symm fun i => if h : (i : ℕ) < d then t ⟨i, h⟩ else 0)
    refine ⟨x, funext fun j => ?_⟩
    simp only [hΦ, LinearMap.pi_apply, LinearMap.comp_apply, hx, Module.Basis.coord_apply]
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp
  have hΦW : ∀ w ∈ W, Φ w = 0 := by
    intro w hw
    funext j
    simp [hΦ, (Submodule.Quotient.mk_eq_zero W).mpr hw]
  -- the extension field and the norm
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero d := ⟨by omega⟩
  set K := FiniteField.Extension F (ringChar F) d
  set ω : Module.Basis (Fin d) F K :=
    Module.finBasisOfFinrankEq F K (FiniteField.finrank_extension F (ringChar F) d)
  set L : (Fin n → F) → K := fun x => ∑ j, Φ (x - p 0) j • ω j with hL
  set f : (Fin n → F) → F := fun x => Algebra.norm F (L x) with hf
  have hzero : ∀ x, f x = 0 ↔ Φ (x - p 0) = 0 := by
    intro x
    simp only [hf, Algebra.norm_eq_zero_iff, hL]
    constructor
    · intro h
      funext j
      exact Fintype.linearIndependent_iff.mp ω.linearIndependent _ h j
    · intro h
      simp [h]
  have hdens : probU {x | f x = 0} = 1 / (Fintype.card F : ℝ) ^ d := by
    have hrank := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrank
    have hker : Nat.card (LinearMap.ker Φ) = Fintype.card F ^ (n - d) := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)]
      congr 1
      omega
    have hcard : (Finset.univ.filter fun x : Fin n → F => id x ∈ {x | f x = 0}).card =
        Fintype.card F ^ (n - d) := by
      rw [← hker, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1 - p 0, by rw [LinearMap.mem_ker]; exact (hzero _).mp x.2⟩
          invFun := fun k => ⟨k.1 + p 0, by
            change f _ = 0
            rw [hzero, id, add_sub_cancel_right]
            exact k.2⟩
          left_inv := fun x => by ext1; simp
          right_inv := fun k => by ext1; simp }
    rw [probU, prob_eq_card, hcard, Fintype.card_fun, Fintype.card_fin]
    push_cast
    have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    rw [show (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - d) * (Fintype.card F : ℝ) ^ d by
      rw [← pow_add]
      congr 1
      omega]
    field_simp
  refine ⟨f, ?_, fun j => ?_, hdens, ?_⟩
  · -- degree at most `d`: the determinant of multiplication
    have hfdet : f = fun x => (Algebra.leftMulMatrix ω (L x)).det := by
      funext x
      exact Algebra.norm_eq_matrix_det ω (L x)
    rw [hfdet]
    have := isPolyFn_det (σ := Fin n) (M := fun x => Algebra.leftMulMatrix ω (L x)) ?_
    · simpa using this
    intro a b
    have hentry : (fun x => Algebra.leftMulMatrix ω (L x) a b) =
        fun x => ∑ j, Φ (x - p 0) j * Algebra.leftMulMatrix ω (ω j) a b := by
      funext x
      simp only [hL, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hentry]
    refine IsPolyFn.sum _ fun j _ => ?_
    have hlin : IsPolyFn 1 fun x : Fin n → F => Φ (x - p 0) j := by
      have h1 := (isPolyFn_dual ((LinearMap.proj j).comp Φ)).sub
        (IsPolyFn.const (((LinearMap.proj j).comp Φ) (p 0)))
      simpa [map_sub] using h1
    simpa [mul_comm] using hlin.const_mul (Algebra.leftMulMatrix ω (ω j) a b)
  · -- vanishing at the points
    rw [hzero]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · exact hΦW _ (Submodule.subset_span ⟨j, rfl⟩)
  · -- the norm polynomial is not identically zero
    have hq2 : (2 : ℝ) ≤ Fintype.card F := by
      exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
    have hlt : probU {x | f x = 0} < 1 := by
      rw [hdens, div_lt_one (by positivity)]
      calc (1 : ℝ) < 2 := by norm_num
        _ = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd1
        _ ≤ (Fintype.card F : ℝ) ^ d := by gcongr
    obtain ⟨x, hx⟩ := exists_notMem_of_prob_lt_one hlt
    exact ⟨x, hx⟩

/-- **A hitting set needs at least `n - d + 2` points.** If a list indexed by `ι` hits every
nonzero `f` of degree at most `d` with `Pr[f(U) = 0] ≤ C q^{-d}` (for some `C ≥ 1` and some
`1 ≤ d ≤ n`), then it has at least `n - d + 2` entries. In particular a seed of `ℓ` bits needs
`2^ℓ ≥ n - d + 2`, i.e. `Ω(log n)` bits when `n - d ≥ n^{Ω(1)}`, so the `o(d log n)` bound cannot
hold for fixed positive `d`. -/
theorem card_ge_of_hits {C : ℝ} (hC : 1 ≤ C) {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {ι : Type*} [Fintype ι] (H : ι → Fin n → F)
    (hH : ∀ f : (Fin n → F) → F, IsPolyFn d f → (∃ x, f x ≠ 0) →
      probU {x | f x = 0} ≤ C / (Fintype.card F : ℝ) ^ d → ∃ i, f (H i) ≠ 0) :
    n - d + 2 ≤ Fintype.card ι := by
  by_contra hlt
  push Not at hlt
  set N := Fintype.card ι
  set eι := Fintype.equivFin ι
  let p : Fin (n - d + 1) → Fin n → F := fun j =>
    if hN : 0 < N then H (eι.symm ⟨min j (N - 1), by omega⟩) else 0
  obtain ⟨f, hf, hfp, hdens, hne⟩ := exists_norm_poly hd1 hdn p
  have hprob : probU {x | f x = 0} ≤ C / (Fintype.card F : ℝ) ^ d := by
    rw [hdens]
    gcongr
  obtain ⟨i, hi⟩ := hH f hf hne hprob
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨i⟩
  have hiN : ((eι i : Fin N) : ℕ) < n - d + 1 := by
    have := (eι i).2
    omega
  have hpi : p ⟨eι i, hiN⟩ = H i := by
    simp only [p, hN, dite_true]
    congr
    rw [Equiv.symm_apply_eq]
    ext
    simp only
    have := (eι i).2
    omega
  exact hi (hpi ▸ hfp _)

/-- Seed form of the lower bound: a generator `{0,1}^ℓ → F^n` with the hitting property of
Corollary `hit` for degree `d` has `n - d + 2 ≤ 2^ℓ`. -/
theorem two_pow_ge_of_hits {C : ℝ} (hC : 1 ≤ C) {n d ℓ : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (G : (Fin ℓ → Bool) → Fin n → F) (hG : HitsRare C G) : n - d + 2 ≤ 2 ^ ℓ := by
  have := card_ge_of_hits hC hd1 hdn G (hG d)
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this

end Quant.Small
