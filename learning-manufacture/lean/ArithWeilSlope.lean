module

public import ArithWeilLocal

/-! Logarithmic derivatives take products to sums off the zero
set. The formula for orbit polynomials gives exactly a field trace. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K J : Type} [Field K] {s : Finset J} {v : J → K} {i j : J}

def slope (P : K[X]) (a : K) := (derivative P).eval a / P.eval a

theorem slope_mul {P Q : K[X]} {a : K} (hp : P.eval a ≠ 0) (hq : Q.eval a ≠ 0) :
    slope (P*Q) a = slope P a + slope Q a := by
  simp only [slope,derivative_mul,eval_add,eval_mul]
  field_simp

theorem slope_prod (s : Finset J) (v : J → K) (a : K) (h : ∀ i ∈ s, a-v i ≠ 0) :
    slope (∏ i ∈ s, (X-C (v i))) a = ∑ i ∈ s, (a-v i)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp [slope]
  | @insert i s hi ih =>
    have he (j) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,slope_mul _ _,ih he]
    · simp [slope,one_div]
    · simpa only [eval_sub,eval_X,eval_C] using h i (mem_insert_self _ _)
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr (fun j hj => by simpa using he j hj)

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem orbit_nonzero [Fintype L] [Fintype K] (x : L) (a : K) :
    (orbitPoly K x).eval a ≠ 0 ↔ algebraMap K L a - x ≠ 0 := by
  have he (σ : Gal(L/K)) : algebraMap K L a - σ x = σ (algebraMap K L a - x) := by
    rw [map_sub,σ.commutes]
  rw [← map_ne_zero_iff (algebraMap K L) (FaithfulSMul.algebraMap_injective K L),
    ← eval_map_apply,orbit_map,eval_prod]
  simp only [eval_sub,eval_X,eval_C,he,prod_ne_zero_iff,mem_univ,
    map_ne_zero_iff _ (AlgEquiv.injective _),forall_const]

theorem orbit_slope [Fintype L] [Fintype K] (x : L) (a : K) (ha : algebraMap K L a - x ≠ 0) :
    slope (orbitPoly K x) a = Algebra.trace K L (algebraMap K L a - x)⁻¹ := by
  apply FaithfulSMul.algebraMap_injective K L
  rw [slope,map_div₀,← eval_map_apply,← eval_map_apply,← derivative_map,orbit_map,trace_eq_sum_automorphisms]
  have he (σ : Gal(L/K)) : algebraMap K L a - σ x = σ (algebraMap K L a - x) := by
    rw [map_sub,σ.commutes]
  refine (slope_prod univ (fun σ : Gal(L/K) => σ x) _ ?_).trans ?_
  · intro σ _
    rw [he]
    exact (map_ne_zero_iff _ σ.injective).mpr ha
  simp only [map_inv₀,he]

end Arithmetic.Weil
