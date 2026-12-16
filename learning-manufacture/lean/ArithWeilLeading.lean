module

public import ArithWeilColumns

/-! An auxiliary polynomial with a nonzero weight array has a nonzero first term and bounded degree. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
open CharacterSum (Key initial)
variable {K : Type} [Field K] {q B m : ℕ}

theorem auxiliary_ne (hq : 0 < q) {g : K[X]} (hg : g.eval 0 ≠ 0)
    {w : Key q B → K} (hw : w ≠ 0) : auxiliary (X*g) w ≠ 0 := by
  let s := univ.filter (fun a => w a ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hw
    funext a
    by_contra ha
    exact h ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨a,ha,hl⟩ := exists_min_image s initial hs
  have he : (auxiliary (X*g) w).coeff (initial a) = w a * (g.eval 0)^CharacterSum.exponent a := by
    rw [auxiliary,finsetSum_coeff,sum_eq_single a]
    · rw [coeff_C_mul,column_eq,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
        coeff_zero_eq_eval_zero,eval_pow]
    · intro b _ h
      by_cases hw' : w b = 0
      · simp [hw']
      have hu := hl b (mem_filter.mpr ⟨mem_univ _,hw'⟩)
      have hi : initial a < initial b := lt_of_le_of_ne hu ((initial_injective hq).ne h.symm)
      rw [coeff_C_mul,column_eq,coeff_X_pow_mul',ite_eq_right hi.not_ge,mul_zero]
    simp
  intro h
  rw [h,coeff_zero] at he
  exact mul_ne_zero (mem_filter.mp ha).2 (pow_ne_zero _ hg) he.symm

theorem auxiliary_degree {f : K[X]} (hf : f.natDegree ≤ m)
    (w : Key q B → K) : (auxiliary f w).natDegree ≤ q*(B+m+1) := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
    ((Nat.add_le_add_left natDegree_mul_le _).trans ?_))
  rw [natDegree_pow,natDegree_X_pow,natDegree_pow,natDegree_X_pow,mul_add,mul_add,mul_one]
  have hr : CharacterSum.exponent a ≤ q := by unfold CharacterSum.exponent; split <;> omega
  have := Nat.mul_le_mul hr hf
  have := Nat.mul_le_mul_left q a.2.1.isLt.le
  omega

end Arithmetic.Weil
