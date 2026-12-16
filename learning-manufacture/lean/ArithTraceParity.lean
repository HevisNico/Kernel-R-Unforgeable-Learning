module

public import ArithTraceRestore

/-! Unconditional cancellation for shifted inverses with arbitrary
nonzero binary masks. The explicit constant leaves room for restoring
the poles and is independent of the extension degree. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K J : Type} [Field K] [Fintype K] [Algebra F K] {s : Finset J} {v c : J → K} {i : J}

theorem centered (hi : i ∈ s) (hv : Set.InjOn v s) (hz : v i = 0) (hc : c i ≠ 0) :
    |∑ x : K, sign (Algebra.trace F K (∑ j ∈ s, c j*(x+v j)⁻¹))| ≤
      66*s.card*Real.sqrt (Fintype.card K) + 2*s.card := by
  let f := fun x => Algebra.trace F K (∑ j ∈ s, c j*(x+v j)⁻¹)
  have he (b) : sign b * ∑ x, sign (f x) ≤ 66*s.card*Real.sqrt (Fintype.card K) + 2*s.card := by
    rw [sign_count,sub_le_iff_le_add]
    have hh := restore_class hi hv hz hc b
    simpa only [f,add_assoc,add_comm,add_left_comm] using hh
  have hh := he 1
  have hl := he 0
  simp only [sign,one_ne_zero,ite_false,ite_true,neg_one_mul,one_mul] at hh hl
  exact abs_le.mpr ⟨neg_le.mp hh,hl⟩

theorem parity (s : Finset J) (v : J → K) (l : J → Mask K)
    (hs : s.Nonempty) (hv : Set.InjOn v s) (hl : ∀ j ∈ s, l j ≠ 0) :
    |𝔼 x : K, sign (∑ j ∈ s, l j (x+v j)⁻¹)| ≤ beta (Fintype.card K) (64*s.card) := by
  obtain ⟨i,hi⟩ := hs
  choose c hc using fun j => represent (hl i hi) (l j)
  obtain ⟨a,ha,ht⟩ := mask_trace (hl i hi)
  have hn : c i ≠ 0 := by
    intro he
    apply hl i hi
    rw [← hc i,he]
    ext x; simp [scale]
  let w := fun j => v j - v i
  have hu : Set.InjOn w s := fun j hj k hk he => hv hj hk (sub_left_inj.mp he)
  have he (x : K) : ∑ j ∈ s, l j (x-v i+v j)⁻¹ =
      Algebra.trace F K (∑ j ∈ s, a*c j*(x+w j)⁻¹) := by
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_assoc,← ht,show x-v i+v j = x+w j by unfold w; ring]
    exact (DFunLike.congr_fun (hc j) _).symm
  have hh := centered (c := fun j => a*c j) hi hu (sub_self _) (mul_ne_zero ha hn)
  rw [expect_eq_sum_div_card,card_univ,abs_div,Nat.abs_cast,beta,Nat.cast_mul,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Equiv.sum_comp (Equiv.subRight (v i)) (fun x => sign (∑ j ∈ s, l j (x+v j)⁻¹))]
  simp only [Equiv.subRight_apply,he]
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_)
  all_goals
    have := (show (1:ℝ) ≤ s.card by exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨i,hi⟩))
    linarith

end BinarySum

end Arithmetic
