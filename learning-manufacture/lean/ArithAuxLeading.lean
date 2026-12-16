module

public import ArithAuxiliary

/-! A simple zero at the origin separates the initial coefficients.
A nonzero array of weights therefore gives a nonzero polynomial. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p B : ℕ} [Fact p.Prime]

theorem auxiliary_ne {g : (ZMod p)[X]} (hg : g.eval 0 ≠ 0)
    {w : Key p B → ZMod p} (hw : w ≠ 0) : auxiliary (X*g) w ≠ 0 := by
  let s := univ.filter (fun a => w a ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hw
    funext a
    by_contra ha
    exact h ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨a,ha,hl⟩ := exists_min_image s initial hs
  have he : (auxiliary (X*g) w).coeff (initial a) = w a * (g.eval 0)^exponent a := by
    rw [auxiliary,finsetSum_coeff,sum_eq_single a]
    · rw [coeff_C_mul,term_eq,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
        coeff_zero_eq_eval_zero,eval_pow]
    · intro b _ h
      by_cases hw' : w b = 0
      · simp [hw']
      have hu := hl b (mem_filter.mpr ⟨mem_univ _,hw'⟩)
      have hi : initial a < initial b := lt_of_le_of_ne hu (initial_injective.ne h.symm)
      rw [coeff_C_mul,term_eq,coeff_X_pow_mul',ite_eq_right hi.not_ge,mul_zero]
    simp
  intro h
  rw [h,coeff_zero] at he
  exact mul_ne_zero (mem_filter.mp ha).2 (pow_ne_zero _ hg) he.symm

theorem auxiliary_degree {f : (ZMod p)[X]} (hf : f.natDegree ≤ 32)
    (w : Key p B → ZMod p) : (auxiliary f w).natDegree ≤ p*(B+33) := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  refine (natDegree_C_mul_le _ _).trans ?_
  unfold term
  refine natDegree_mul_le.trans (le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_)
  rw [natDegree_X_pow,natDegree_pow,natDegree_X_pow,natDegree_pow]
  have hr : exponent a ≤ p := by unfold exponent; split <;> omega
  have := Nat.mul_le_mul hr hf
  have := Nat.mul_le_mul_right p a.2.1.isLt.le
  rw [mul_add,mul_comm p B]
  omega

end CharacterSum

end Arithmetic
