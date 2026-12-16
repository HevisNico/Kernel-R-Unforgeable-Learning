module

public import ExposureBinary
public import Mathlib.LinearAlgebra.Vandermonde

/-! Two uses of the Vandermonde determinant. Sparse binary perturbations
remain distinct and a complete vector of evaluations determines the coefficients. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {D E I J : Type} [Field D] [Algebra F D] [Field E] [Fintype I] [DecidableEq I]
  {K M : ℕ}

def address (α : I → D) (K : ℕ) : (I → F) →ₗ[F] (Fin K → D) where
  toFun x j := ∑ i, x i • (α i ^ j.val)
  map_add' x y := by funext j; simp [add_smul,sum_add_distrib]
  map_smul' c x := by funext j; simp [mul_smul,Finset.smul_sum]

omit [DecidableEq I] in
theorem sparse {α : I → D} (hα : Function.Injective α)
    {s : Finset I} (hs : s.card = K) {x : I → F} (hx : ∀ i ∉ s, x i = 0)
    (hz : address α K x = 0) : x = 0 := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = K by rwa [Fintype.card_coe])).symm
  let f := fun j => α (e j)
  let v := fun j => algebraMap F D (x (e j))
  have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext (hα he))
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    have hh : (∑ j, x j • (α j ^ i.val)) = 0 := congrFun hz i
    rw [← sum_subset (subset_univ s) (fun j _ hj => by rw [hx j hj,zero_smul]),
      sum_subtype s (fun _ => Iff.rfl)] at hh
    refine Eq.trans ?_ hh
    exact Fintype.sum_equiv e _ _ fun j => (Algebra.smul_def _ _).symm
  funext i
  by_cases hi : i ∈ s
  · obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have h := congrFun hv j
    apply (algebraMap F D).injective
    simpa [v,hj] using h
  exact hx _ hi

theorem separate {α : I → D} (hα : Function.Injective α)
    {s : Finset I} (hs : s.card = K) :
    Function.Injective (fun z => address α K (vector s z)) := by
  intro z w he
  apply vector_inj s
  apply sub_eq_zero.mp
  apply sparse hα hs
  · intro i hi; simp [vector,hi]
  rw [map_sub]
  exact sub_eq_zero.mpr he

def evaluate (u : Fin M → E) (x : E) := ∑ i, u i * x ^ i.val

theorem eval_add (u v : Fin M → E) (x : E) :
    evaluate (u+v) x = evaluate u x + evaluate v x := by
  simp [evaluate,add_mul,sum_add_distrib]

theorem interpolate [Fintype E] [Fintype J] [DecidableEq J] {z : J → E}
    (hz : Function.Injective z) (hj : Fintype.card J = M) :
    Function.Surjective (fun u : Fin M → E => fun j => evaluate u (z j)) := by
  let e := (Fintype.equivFinOfCardEq hj).symm
  apply Function.Bijective.surjective
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_fun,Fintype.card_fun,hj,Fintype.card_fin]⟩
  intro u v he
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (hz.comp e.injective)
  intro j
  simp only [Pi.sub_apply,Function.comp_apply,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he (e j))

end Exposure
