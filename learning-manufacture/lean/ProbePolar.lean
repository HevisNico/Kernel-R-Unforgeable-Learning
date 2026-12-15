module

public import ProbeDerivative
public import QuarticBound

/-! Four differences of an ordered quartic, without division. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open Cubic (six mask)
variable {I F : Type} [Field F]

abbrev Tensor (I F : Type) := I × I × I × I → F

def inc (u : I → F) (g : (I → F) → F) (x : I → F) := g (x+u) - g x

def times (i : I) (g : (I → F) → F) (x : I → F) := x i * g x

theorem product (i : I) (g : (I → F) → F) (v x : I → F) :
    inc v (times i g) x = x i * inc v g x + v i * g (x+v) := by
  simp only [inc,times,Pi.add_apply]
  ring

theorem twice (i : I) (g : (I → F) → F) (v w x : I → F) :
    inc w (inc v (times i g)) x = x i * inc w (inc v g) x +
      w i * inc v g (x+w) + v i * inc w g (x+v) := by
  rw [inc,product,product,Pi.add_apply,inc.eq_def w (inc v g),inc.eq_def w g,add_right_comm x v w]
  ring

theorem thrice (i : I) (g : (I → F) → F) (v w u x : I → F) :
    inc u (inc w (inc v (times i g))) x = x i * inc u (inc w (inc v g)) x +
      u i * inc w (inc v g) (x+u) + w i * inc u (inc v g) (x+w) +
      v i * inc u (inc w g) (x+v) := by
  rw [inc,twice,twice,Pi.add_apply,inc.eq_def u (inc w (inc v g)),inc.eq_def u (inc v g),inc.eq_def u (inc w g),
    add_right_comm x w u,add_right_comm x v u]
  ring

theorem three (t : I × I × I) (v w u x : I → F) :
    inc u (inc w (inc v (Cubic.monomial t))) x = six t v w u := by
  have e := Cubic.polarization t (x+v) x w u
  rw [add_sub_cancel_left] at e
  simpa only [inc,add_right_comm x v u,add_right_comm x v w,add_right_comm (x+u) v w] using e

def polarTerm (t : I × I × I × I) (v w u z : I → F) :=
  z t.1 * six t.2 v w u + u t.1 * six t.2 v w z +
    w t.1 * six t.2 v u z + v t.1 * six t.2 w u z

theorem four (t : I × I × I × I) (v w u z x : I → F) :
    inc z (inc u (inc w (inc v (times t.1 (Cubic.monomial t.2))))) x =
      polarTerm t v w u z := by
  rw [inc,thrice,thrice,Pi.add_apply,three,three,add_right_comm x z u,
    add_right_comm x z w,add_right_comm x z v]
  have e (a c r : I → F) := sub_eq_iff_eq_add.mp
    (show inc c (inc a (Cubic.monomial t.2)) (r+z) -
      inc c (inc a (Cubic.monomial t.2)) r = six t.2 a c z from three _ _ _ _ _)
  rw [e,e,e,polarTerm]
  ring

variable [Fintype I]

def form (C : Tensor I F) (x : I → F) := ∑ t, C t * times t.1 (Cubic.monomial t.2) x

def polar (C : Tensor I F) (v w : I → F) : (I → F) →ₗ[F] (I → F) →ₗ[F] F := by
  refine LinearMap.mk₂ F (fun u z => ∑ t, C t * polarTerm t v w u z) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [polarTerm,six,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem constant (C : Tensor I F) (v w u z x : I → F) :
    inc z (inc u (inc w (inc v (form C)))) x = polar C v w u z := by
  simp only [inc,form,← Finset.sum_sub_distrib,polar,LinearMap.mk₂_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [← mul_sub]
  exact congrArg (C t * ·) (four t v w u z x)

end ProbeBounds.Quartic
