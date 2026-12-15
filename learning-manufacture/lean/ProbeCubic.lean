module

public import ProbeRank
public import Mathlib.LinearAlgebra.BilinearMap

/-! The mixed second difference of a cubic derivative. Each ordered
entry contributes all six assignments of the three increments. No
division occurs, including in characteristics two and three. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Cubic

variable {I F : Type} [Field F]

abbrev Tensor (I F : Type) := I × I × I → F

def monomial (t : I × I × I) (x : I → F) := x t.1 * x t.2.1 * x t.2.2

def six (t : I × I × I) (v u w : I → F) :=
  let i := t.1
  let j := t.2.1
  let k := t.2.2
  v i * (u j * w k + w j * u k) + v j * (u i * w k + w i * u k) +
    v k * (u i * w j + w i * u j)

theorem polarization (t : I × I × I) (x y u w : I → F) :
    ((monomial t (x+w+u) - monomial t (y+w+u)) -
      (monomial t (x+w) - monomial t (y+w))) -
    ((monomial t (x+u) - monomial t (y+u)) - (monomial t x - monomial t y)) =
      six t (x-y) u w := by
  simp only [monomial,six,Pi.add_apply,Pi.sub_apply]
  ring

variable [Fintype I]

def form (C : Tensor I F) (x : I → F) := ∑ t, C t * monomial t x

def polar (C : Tensor I F) (v : I → F) : (I → F) →ₗ[F] (I → F) →ₗ[F] F := by
  refine LinearMap.mk₂ F (fun u w => ∑ t, C t * six t v u w) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [six,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem difference (C : Tensor I F) (x y u w : I → F) :
    ((form C (x+w+u) - form C (y+w+u)) - (form C (x+w) - form C (y+w))) -
    ((form C (x+u) - form C (y+u)) - (form C x - form C y)) =
      polar C (x-y) u w := by
  simp only [form,← Finset.sum_sub_distrib,polar,LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [← mul_sub,polarization]

variable [DecidableEq I]

def mask (S : Finset I) : (I → F) →ₗ[F] (I → F) where
  toFun x i := if i ∈ S then x i else 0
  map_add' x y := by funext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i ∈ S <;> simp [h]

def mixed (C : Tensor I F) (v : I → F) (U W : Finset I) :
    (I → F) →ₗ[F] (I → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun u w => polar C v (mask U u) (mask W w))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

end ProbeBounds.Cubic
