module

public import QuantSmallViola
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Polynomial.Roots

/-! # A field version of the small-bias construction of Alon, Goldreich, Håstad and Peralta

Section "Generating one sample" of the note. For a finite extension `K` of `F` and a surjective
`F`-linear functional `λ : K → F`, the family indexed by `(u, v) ∈ K × K` with coordinates
`X_i = λ (v u^i)` (`0 ≤ i < n`) has bias at most `n / |K|` for every nontrivial character of
`F^n`: for coefficients `c ≠ 0` the character is applied to `λ (v p_c(u))` with
`p_c = ∑ c_i T^i`, averaging over `v` kills every `u` that is not a root of `p_c`, and `p_c`
has at most `n` roots. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset Polynomial
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]
variable {K : Type*} [Field K] [Fintype K] [Algebra F K]

/-- The AGHP family: `(u, v) ↦ (λ (v u^i))_{i < n}`. -/
def aghp (lam : K →ₗ[F] F) (n : ℕ) : K × K → Fin n → F :=
  fun p i => lam (p.2 * p.1 ^ (i : ℕ))

/-- The polynomial `p_c = ∑ c_i T^i` over `K`. -/
def coeffPoly {n : ℕ} (c : Fin n → F) : K[X] :=
  ∑ i : Fin n, C (algebraMap F K (c i)) * X ^ (i : ℕ)

omit [Fintype F] [Fintype K] in
theorem coeffPoly_coeff {n : ℕ} (c : Fin n → F) (i : Fin n) :
    (coeffPoly (K := K) c).coeff i = algebraMap F K (c i) := by
  rw [coeffPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : (i : ℕ) ≠ j := fun h => hji (Fin.ext h.symm)
    simp [hne]
  · simp

omit [Fintype F] [Fintype K] in
theorem coeffPoly_ne_zero {n : ℕ} {c : Fin n → F} (hc : c ≠ 0) : coeffPoly (K := K) c ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  intro h0
  have := coeffPoly_coeff (K := K) c i
  rw [h0, coeff_zero] at this
  exact hi ((map_eq_zero_iff _ (algebraMap F K).injective).mp this.symm)

omit [Fintype F] [Fintype K] in
theorem coeffPoly_natDegree {n : ℕ} (c : Fin n → F) : (coeffPoly (K := K) c).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact i.2.le

omit [Fintype F] [Fintype K] in
theorem dot_aghp (lam : K →ₗ[F] F) {n : ℕ} (c : Fin n → F) (u v : K) :
    c ⬝ᵥ aghp lam n (u, v) = lam (v * (coeffPoly c).eval u) := by
  simp only [dotProduct, aghp, coeffPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul (c i), ← LinearMap.map_smul, Algebra.smul_def]
  ring_nf

omit [Fintype F] in
/-- Averaging a nontrivial character of `K` composed with `λ` over a line through zero. -/
theorem expect_lam_mul {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (lam : K →ₗ[F] F)
    (hlam : Function.Surjective lam) (w : K) :
    𝔼 v : K, ψ (lam (v * w)) = if w = 0 then 1 else 0 := by
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, ite_false]
    rw [Fintype.expect_eq_sum_div_card]
    have hre : ∑ v : K, ψ (lam (v * w)) = ∑ v : K, ψ (lam v) :=
      Fintype.sum_equiv (Equiv.mulRight₀ w hw) _ _ fun _ => rfl
    have hne : ψ.compAddMonoidHom lam.toAddMonoidHom ≠ 1 := by
      obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
      obtain ⟨b, rfl⟩ := hlam a
      exact AddChar.ne_one_iff.mpr ⟨b, ha⟩
    have := AddChar.sum_eq_zero_of_ne_one hne
    simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe] at this
    rw [hre, this, zero_div]

omit [Fintype F] in
/-- The AGHP family has bias at most `n / |K|`. -/
theorem aghp_smallBias {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (lam : K →ₗ[F] F)
    (hlam : Function.Surjective lam) (n : ℕ) :
    SmallBias ψ (aghp lam n) ((n : ℝ) / Fintype.card K) := by
  intro c hc
  set p := coeffPoly (K := K) c
  have hp : p ≠ 0 := coeffPoly_ne_zero hc
  have h1 : 𝔼 x : K × K, ψ (c ⬝ᵥ aghp lam n x) =
      𝔼 u : K, ((if p.eval u = 0 then 1 else 0 : ℝ) : ℂ) := by
    rw [← univ_product_univ, expect_product]
    refine expect_congr rfl fun u _ => ?_
    simp_rw [dot_aghp, expect_lam_mul hψ lam hlam]
    split_ifs <;> simp
  rw [h1, ← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (expect_nonneg fun _ _ => by split_ifs <;> norm_num),
    Fintype.expect_eq_sum_div_card]
  gcongr
  rw [Finset.sum_boole]
  have hsub : (univ.filter fun u => p.eval u = 0).val ⊆ p.roots := by
    intro u hu
    rw [mem_roots hp]
    simpa using hu
  exact_mod_cast (card_le_degree_of_subset_roots hsub).trans (coeffPoly_natDegree c)

omit [Fintype F] [Fintype K] in
/-- A surjective linear functional on a nonzero finite-dimensional space. -/
theorem exists_surjective_functional [FiniteDimensional F K] :
    ∃ lam : K →ₗ[F] F, Function.Surjective lam := by
  have hpos : 0 < Module.finrank F K := Module.finrank_pos
  let b := Module.finBasis F K
  refine ⟨b.coord ⟨0, hpos⟩, fun t => ⟨t • b ⟨0, hpos⟩, by simp⟩⟩

end Quant.Small
