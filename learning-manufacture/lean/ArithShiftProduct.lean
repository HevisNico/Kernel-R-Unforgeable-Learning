module

public import ArithAuxCancellation

/-! Anchor one factor at zero. All shifts outside a set of at most
sixteen elements keep this root simple in the doubled product. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (c : J → ZMod p)

def poly (s : Finset J) (z : ZMod p) := ∏ j ∈ s, (X + C (z + c j))

def exceptions (i : J) := univ.image (fun j => c i - c j)

def rest (i : J) (h : ZMod p) :=
  poly c (univ.erase i) (-c i) * poly c univ (-c i+h)

omit [Fintype J] in
theorem poly_degree (s : Finset J) (z : ZMod p) : (poly c s z).natDegree ≤ s.card := by
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_X_add_C,sum_const,smul_eq_mul,mul_one,le_refl]

theorem doubled (i : J) (h : ZMod p) :
    X * rest c i h = poly c univ (-c i) * poly c univ (-c i+h) := by
  rw [rest,← mul_assoc]
  unfold poly
  rw [← mul_prod_erase univ (fun j => X + C (-c i + c j)) (mem_univ i)]
  simp

theorem doubled_degree (hc : Fintype.card J ≤ 16) (i : J) (h : ZMod p) :
    (X * rest c i h).natDegree ≤ 32 := by
  rw [doubled]
  refine natDegree_mul_le.trans ((Nat.add_le_add (poly_degree _ _ _) (poly_degree _ _ _)).trans ?_)
  rw [card_univ]
  omega

theorem simple (hc : Function.Injective c) (i : J) {h : ZMod p} (hh : h ∉ exceptions c i) :
    (rest c i h).eval 0 ≠ 0 := by
  simp only [rest,poly,eval_mul,eval_prod,Polynomial.eval_add,eval_X,eval_C,zero_add]
  apply mul_ne_zero
  · apply prod_ne_zero_iff.mpr
    intro j hj
    exact fun he => (mem_erase.mp hj).1 (hc (by linear_combination he))
  apply prod_ne_zero_iff.mpr
  intro j hj he
  exact hh (mem_image.mpr ⟨j,hj,by linear_combination -he⟩)

end CharacterSum

end Arithmetic
