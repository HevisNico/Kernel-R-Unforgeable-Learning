module

public import ArithWeilMixedDegree

/-! The next coefficient gives the trace. Evaluation with the degree sign gives a field norm. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

theorem orbit_trace (x : L) : -(orbitPoly K x).nextCoeff = Algebra.trace K L x := by
  apply FaithfulSMul.algebraMap_injective K L
  rw [map_neg,← nextCoeff_map_eq,orbit_map,trace_eq_sum_automorphisms,
    Monic.nextCoeff_prod _ _ (fun σ _ => monic_X_sub_C (σ x))]
  simp only [next_linear,sum_neg_distrib,neg_neg]

theorem orbit_norm (x : L) (a : K) :
    (-1)^(orbitPoly K x).natDegree * (orbitPoly K x).eval a =
      Algebra.norm K (x - algebraMap K L a) := by
  apply FaithfulSMul.algebraMap_injective K L
  rw [map_mul,map_pow,map_neg,map_one,← eval_map_apply,orbit_map,eval_prod,
    Algebra.norm_eq_prod_automorphisms,orbit_degree,← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card,← card_univ,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro σ _
  rw [map_sub,σ.commutes,eval_sub,eval_X,eval_C,neg_one_mul,neg_sub]

end Arithmetic.Weil
