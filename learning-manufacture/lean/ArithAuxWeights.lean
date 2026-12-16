module

public import ArithAuxConditions

/-! There are more free coefficients than derivative constraints.
Subtract two arrays with identical constraint coefficients. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p B D : ℕ} [Fact p.Prime]

theorem condition_sub (f : (ZMod p)[X]) (u : ZMod p) (v w : Key p B → ZMod p) (r : ℕ) :
    condition f u (v-w) r = condition f u v r - condition f u w r := by
  simp only [condition,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]

theorem weights {f : (ZMod p)[X]} (hf : f.natDegree ≤ 32) (u : ZMod p)
    (hd : D*(p/2+B+32*D+1) < 2*(B*(p/2))) :
    ∃ w : Key p B → ZMod p, w ≠ 0 ∧ ∀ r < D, condition f u w r = 0 := by
  let L := p/2+B+32*D+1
  let h := fun (w : Key p B → ZMod p) (r : Fin D) (i : Fin L) =>
    (condition f u w r.val).coeff i.val
  have hc : Fintype.card (Fin D → Fin L → ZMod p) < Fintype.card (Key p B → ZMod p) := by
    simp only [Fintype.card_fun,Key,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card]
    rw [← pow_mul,mul_comm L]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hd
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt h hc
  refine ⟨v-w,sub_ne_zero.mpr hne,?_⟩
  intro r hr
  rw [condition_sub,sub_eq_zero]
  ext i
  by_cases hi : i < L
  · exact congrFun (congrFun he ⟨r,hr⟩) ⟨i,hi⟩
  have hh (z : Key p B → ZMod p) : (condition f u z r).coeff i = 0 := by
    exact coeff_eq_zero_of_natDegree_lt ((condition_degree hf u z r).trans_lt
      (by unfold L at hi; omega))
  rw [hh,hh]

end CharacterSum

end Arithmetic
