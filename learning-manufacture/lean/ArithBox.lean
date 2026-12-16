module

public import ArithCorners

/-! The box inequality with any finite number of omitted slots and a real
kernel of arbitrary sign. In particular its right side is nonnegative. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Function
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

def Omits (s : Finset I) (g : I → (I → A) → ℝ) : Prop :=
  ∀ i ∈ s, (∀ z, |g i z| ≤ 1) ∧ (∀ z a, g i (update z i a) = g i z)

theorem box_inequality (s : Finset I) (K : (I → A) → ℝ) (g : I → (I → A) → ℝ)
    (hg : Omits s g) : (𝔼 z, K z * ∏ j ∈ s, g j z)^(2^s.card) ≤ box s K := by
  induction s using Finset.induction_on generalizing K g with
  | empty => simp [box]
  | @insert i s hi ih =>
    let H := fun z => K z * ∏ j ∈ s, g j z
    have hh (z) : K z * ∏ j ∈ insert i s, g j z = H z * g i z := by
      rw [prod_insert hi]; unfold H; ring
    simp_rw [hh,card_insert_of_notMem hi,split_box hi]
    have h := hg i (mem_insert_self _ _)
    refine (eliminate i H _ h.1 h.2 _).trans ?_
    apply expect_le_expect
    intro a _
    apply expect_le_expect
    intro b _
    let f := fun j z => g j (update z i a)*g j (update z i b)
    have hf : Omits s f := by
      intro j hj
      have hm := hg j (mem_insert_of_mem hj)
      constructor
      · intro z
        rw [show f j z = _ from rfl,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hm.1 _)).trans (hm.1 _)
      intro z c
      have hn : j ≠ i := by rintro rfl; contradiction
      unfold f
      rw [update_comm hn,update_comm hn,hm.2,hm.2]
    have hu (z) : H (update z i a)*H (update z i b) =
        K (update z i a)*K (update z i b) * ∏ j ∈ s, f j z := by
      unfold H f; rw [prod_mul_distrib]; ring
    simp_rw [hu]
    exact ih _ f hf

theorem box_nonnegative (s : Finset I) (hs : s.Nonempty) (K : (I → A) → ℝ) :
    0 ≤ box s K := by
  have he := box_inequality s K (fun _ _ => 0) (by simp [Omits])
  obtain ⟨i,hi⟩ := hs
  have hh : ∏ _ ∈ s, (0:ℝ) = 0 := prod_eq_zero hi rfl
  simpa only [hh,mul_zero,Fintype.expect_const,zero_pow (by positivity : 2^s.card ≠ 0)] using he

end Arithmetic
