module

public import KernelFourier
public import Mathlib.Algebra.Polynomial.Roots

/-! Character bias of ordered powers with two uniform coordinate words. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Power
open scoped BigOperators Classical
open Polynomial
variable {F K T J : Type} [Field F] [Field K] [Algebra F K] [Fintype T]
  [DecidableEq T] [Fintype J] [DecidableEq J]

def poly (K : Type) [Field K] [Algebra F K] (idx : T → ℕ) (l : (T → F) →ₗ[F] F) :=
  ∑ t, C (algebraMap F K (l (Pi.single t 1))) * X ^ idx t

theorem expand (l : (T → F) →ₗ[F] F) (x : T → F) :
    l x = ∑ t, l (Pi.single t 1) * x t := by
  have e : (∑ i, x i • (Pi.single i 1 : T → F)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← e,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem nonzero (idx : T → ℕ) (inj : Function.Injective idx) (l : (T → F) →ₗ[F] F)
    (ne : l ≠ 0) : poly K idx l ≠ 0 := by
  intro h
  have vanish (t : T) : l (Pi.single t 1) = 0 := by
    have e := congrArg (fun p : Polynomial K => p.coeff (idx t)) h
    simp only [poly,finsetSum_coeff,coeff_C_mul_X_pow,inj.eq_iff,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,coeff_zero] at e
    exact (algebraMap F K).injective (by rwa [map_zero])
  apply ne
  exact LinearMap.ext fun x => by rw [expand]; simp [vanish]

variable (e : K ≃ₗ[F] (J → F))

def inner (B : J → F) : K →ₗ[F] F where
  toFun x := ∑ j, e x j * B j
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,mul_assoc]

def coeffs (idx : T → ℕ) (s : (J → F) × (J → F)) (t : T) :=
  inner e s.2 (e.symm s.1 ^ idx t)

omit [DecidableEq J] in
theorem evaluate (idx : T → ℕ) (l : (T → F) →ₗ[F] F) (A B : J → F) :
    l (coeffs e idx (A,B)) = inner e B ((poly K idx l).eval (e.symm A)) := by
  rw [expand,poly,eval_finsetSum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,← Algebra.smul_def,map_smul,smul_eq_mul]
  rfl

variable [Fintype F] {χ : AddChar F ℂ}

theorem orthogonal (hχ : χ ≠ 0) (x : K) :
    (𝔼 B, χ (inner e B x)) = if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · simp [h]
  rw [ite_eq_right h]
  let L : (J → F) →ₗ[F] F := {
    toFun B := inner e B x
    map_add' B D := by simp [inner,mul_add,Finset.sum_add_distrib]
    map_smul' c B := by simp [inner,Finset.mul_sum,mul_left_comm] }
  have ne : L ≠ 0 := by
    intro g
    apply h
    apply e.injective
    funext i
    have eq := DFunLike.congr_fun g (Pi.single i 1)
    simpa [L,inner,Pi.single_apply] using eq
  exact cancel χ L hχ L ne id (by intro a b; rw [id,map_add,add_sub_cancel_left])

theorem fooled (hχ : χ ≠ 0) (idx : T → ℕ) (inj : Function.Injective idx)
    {D : ℕ} (bound : ∀ t, idx t ≤ D) :
    Sampling.Fooled χ (coeffs e idx) ((D:ℝ) / (Fintype.card F:ℝ) ^ Fintype.card J) := by
  intro l ne
  let P := poly K idx l
  have degree : P.natDegree ≤ D :=
    natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_X_pow_le _ _).trans (bound t)
  let root := fun A => P.eval (e.symm A) = 0
  have count : Fintype.card {A // root A} ≤ D := by
    let enc : {A // root A} → ↥P.roots.toFinset := fun A =>
      ⟨e.symm A.val,Multiset.mem_toFinset.mpr ((mem_roots (nonzero idx inj l ne)).mpr A.property)⟩
    have hi : Function.Injective enc :=
      fun _ _ eq => Subtype.ext (e.symm.injective (congrArg Subtype.val eq))
    have z := Fintype.card_le_of_injective enc hi
    rw [Fintype.card_coe] at z
    exact z.trans (P.roots.toFinset_card_le.trans ((card_roots' P).trans degree))
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp_rw [evaluate,orthogonal e hχ]
  rw [gate root,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by unfold prob; positivity),prob,Fintype.card_fun,Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)

end ProbeBounds.Power
