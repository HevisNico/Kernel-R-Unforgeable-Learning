module

public import ArithHasseColumns

/-! The least occupied row prevents cancellation. The upper degree
bound includes both the Frobenius powers and the trace denominator. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] {n B m : ℕ}

theorem nonzero {f G : K[X]} (hf : f.eval 0 ≠ 0) (hg : G.eval 0 ≠ 0)
    {w : Column n B → K} (hw : w ≠ 0) : combination f (X*G) w ≠ 0 := by
  let s := univ.filter (fun a => w a ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hw
    funext a
    by_contra ha
    exact h ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨a,ha,hl⟩ := exists_min_image s row hs
  obtain ⟨R,hr,he⟩ := column_order hf hg a
  have hh : (combination f (X*G) w).coeff (row a) = w a * R.eval 0 := by
    rw [combination,finsetSum_coeff,sum_eq_single a]
    · rw [coeff_C_mul,he,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
    · intro b _ h
      by_cases hw' : w b = 0
      · simp [hw']
      have hu := hl b (mem_filter.mpr ⟨mem_univ _,hw'⟩)
      have hi : row a < row b := lt_of_le_of_ne hu (row_injective.ne h.symm)
      obtain ⟨P,_,hp⟩ := column_order hf hg b
      rw [coeff_C_mul,hp,coeff_X_pow_mul',ite_eq_right hi.not_ge,mul_zero]
    simp
  intro h
  rw [h,coeff_zero] at hh
  exact mul_ne_zero (mem_filter.mp ha).2 hr hh.symm

theorem degree_bound {f g : K[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree = m)
    (w : Column n B → K) : (combination f g w).natDegree ≤ 2^(n+1)*(B+m) := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
    ((Nat.add_le_add_left natDegree_mul_le _).trans ?_))
  rw [natDegree_pow,natDegree_X_pow,natDegree_X_pow,mul_add]
  have h := branch_degree (n := n) hf hg a.1
  have h' := Nat.mul_le_mul_left (2^(n+1)) (show a.2.1.val + 1 ≤ B by omega)
  rw [mul_add,mul_one] at h'
  rw [pow_succ,mul_assoc (2^n) 2 m,mul_left_comm (2^n) 2 m]
  rw [pow_succ] at h'
  omega

end BinarySum

end Arithmetic
