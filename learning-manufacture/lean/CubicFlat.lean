module

public import QuarticRank
public import PowerBias

/-! A third difference of a polynomial of degree at most three depends only on its cubic coefficients. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Obstruction
open Quartic
open scoped BigOperators Classical

variable {I F : Type} [Fintype I] [Field F]

/-- Ordered coefficients allow repeated indices in every characteristic. -/
structure Polynomial (I F : Type) where
  cubic : Cubic.Tensor I F
  quadratic : I × I → F
  linear : I → F
  constant : F

namespace Polynomial

def eval (P : Polynomial I F) (x : I → F) :=
  Cubic.form P.cubic x + (∑ t : I × I, P.quadratic t * x t.1 * x t.2) +
    (∑ i, P.linear i * x i) + P.constant

theorem third (P : Polynomial I F) (v w u x : I → F) :
    inc u (inc w (inc v P.eval)) x = Cubic.polar P.cubic v u w := by
  have t := Cubic.difference P.cubic (x+v) x u w
  rw [add_sub_cancel_left] at t
  have e (y : I → F) : y+u+w+v = y+v+w+u := by abel
  have a : inc u (inc w (inc v (Cubic.form P.cubic))) x =
      Cubic.polar P.cubic v u w := by
    simp only [inc]
    rw [e,add_right_comm x u w,add_right_comm x u v,add_right_comm x w v]
    rw [← t]
    abel
  simp only [inc,eval,add_sub_add_comm,← Finset.sum_sub_distrib,sub_self,add_zero] at a ⊢
  rw [a]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero ?_)) (Finset.sum_eq_zero ?_)).trans ?_
  all_goals first | (intros; simp only [Pi.add_apply]; ring) | simp

variable [DecidableEq I] {b : ℕ}

def unitPanel (j : Panel I b) : I → F := fun l => if l ∈ j.val then 1 else 0

def color (P : Polynomial I F) (i k : Panel I b) (l : I) (j : Panel I b) :=
  Cubic.polar P.cubic (dir i k) (Pi.single l 1) (unitPanel j)

def free (P : Polynomial I F) (i k r s : Panel I b) :=
  Finset.univ.filter fun l => P.color i k l r = P.color i k l s

theorem flat (P : Polynomial I F) (i k r s : Panel I b) (x y : I → F) :
    difference P.eval (i,k,r,s) (replace (P.free i k r s) x y) =
      difference P.eval (i,k,r,s) x := by
  let u := replace (P.free i k r s) x y - x
  let L : (I → F) →ₗ[F] F := (Cubic.polar P.cubic (dir i k)).flip (dir r s)
  have z : L u = 0 := by
    rw [Power.expand]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : l ∈ P.free i k r s
    · have eq := (Finset.mem_filter.mp h).2
      have a : L (Pi.single l 1) = P.color i k l r - P.color i k l s := by
        unfold color
        rw [← map_sub]
        rfl
      rw [a,eq,sub_self,zero_mul]
    simp [u,replace,h]
  rw [as_inc,as_inc]
  apply sub_eq_zero.mp
  rw [show replace (P.free i k r s) x y + shift k s = x + shift k s + u by
    unfold u; abel]
  exact (P.third (dir i k) (dir r s) u (x+shift k s)).trans z

end Polynomial

end ProbeBounds.Obstruction
