module

public import ArithWeilMixedUniform

/-! In characteristic two one shift already forces a zero. The remaining point contributes at most one. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [Nonempty J]

theorem mixed_two : MixedBound 2 := by
  intro I _ _ c _ ψ
  let i := Classical.arbitrary I
  have he (x : ZMod 2) : |factors c x| ≤ 1 := by
    rw [factors,abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro j _
    by_cases hz : x+c j = 0
    · simp [character,hz]
    simpa only [residue,ite_eq_right hz] using (residue_abs (x+c j)).le
  have hz : factors c (-c i) = 0 := by
    exact prod_eq_zero (mem_univ i) (by rw [character,neg_add_cancel,quadraticChar_zero,Int.cast_zero])
  have ht : (univ.erase (-c i)).card = 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [← add_sum_erase _ _ (mem_univ (-c i)),hz,Complex.ofReal_zero,mul_zero,zero_add]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun x _ => show ‖ψ x * (factors c x:ℂ)‖ ≤ 1 by
      rw [norm_mul,ψ.norm_apply,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact he x)).trans ?_)
  rw [sum_const,ht,one_smul]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos (α := I))
    (Real.one_le_sqrt.mpr (by norm_num))

end Arithmetic.Weil
