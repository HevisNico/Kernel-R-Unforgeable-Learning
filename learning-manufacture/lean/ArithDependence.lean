module

public import ArithTranslate
public import ExposureCollisionTest

/-! A fixed nonempty subset sum vanishes with probability at most one
atom. The union over nonempty subsets gives the exact dependence cost. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Function
variable {I A V : Type} [DecidableEq I] [AddCommGroup V]

def Free (h : I → V) : Prop := ∀ t : Finset I, t.Nonempty → (∑ i ∈ t, h i) ≠ 0

theorem distinct [Module F V] {h : I → V} (hf : Free h) :
    Function.Injective (fun t : Finset I => ∑ i ∈ t, h i) := by
  intro s t e
  have he : ∑ i ∈ s \ t, h i = ∑ i ∈ t \ s, h i := by
    have h₁ := sum_sdiff (s₁ := s ∩ t) (s₂ := s) (inter_subset_left) (f := h)
    have h₂ := sum_sdiff (s₁ := s ∩ t) (s₂ := t) (inter_subset_right) (f := h)
    rw [show s \ (s ∩ t) = s \ t by ext; simp] at h₁
    rw [show t \ (s ∩ t) = t \ s by ext; simp] at h₂
    exact add_right_cancel (h₁.trans (e.trans h₂.symm))
  by_contra hn
  have hu : ((s \ t) ∪ (t \ s)).Nonempty := by
    by_contra hem
    simp [not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at hem
    exact hn (Subset.antisymm hem.1 hem.2)
  apply hf _ hu
  rw [sum_union (by simp [disjoint_left]; tauto),he]
  simpa only [add_smul,one_smul,zero_smul] using
    congrArg (fun c : F => c • ∑ i ∈ t \ s, h i) (double_zero 1)

variable [Fintype I] [Fintype A] [Nonempty A]

theorem one_atom (u : I → A → V) (hu : ∀ i, Injective (u i)) (z : I → A)
    (t : Finset I) (ht : t.Nonempty) :
    prob (fun w => ∑ i ∈ t, dirs u z w i = 0) ≤ 1/(Fintype.card A:ℝ) := by
  obtain ⟨i,hi⟩ := ht
  rw [prob,resample_at i]
  refine le_trans ?_ (Fintype.expect_const (ι := I → A) _).le
  apply expect_le_expect
  intro w _
  let p := fun a => ∑ j ∈ t, dirs u z (update w i a) j = 0
  have he (a) : ∑ j ∈ t, dirs u z (update w i a) j =
      (u i a-u i (z i)) + ∑ j ∈ t.erase i, dirs u z w j := by
    rw [← add_sum_erase _ _ hi]
    congr 1
    · simp [dirs]
    exact sum_congr rfl fun j hj => by simp [dirs,(mem_erase.mp hj).1]
  have hs : (univ.filter p).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    have ee := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    rw [he,he] at ee
    exact hu i (sub_left_inj.mp (add_right_cancel ee))
  rw [expect_eq_sum_div_card,card_univ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ∑ a, ind (p a) ≤ 1
  simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hs

theorem dependence (u : I → A → V) (hu : ∀ i, Injective (u i)) (z : I → A) :
    prob (fun w => ¬ Free (dirs u z w)) ≤
      ((2^Fintype.card I-1:ℕ):ℝ) / Fintype.card A := by
  let s := (univ : Finset I).powerset.erase ∅
  have hc : s.card = 2^Fintype.card I-1 := by
    rw [show s = _ from rfl,card_erase_of_mem (by simp),card_powerset,card_univ]
  rw [← hc,← mul_one_div]
  refine union_bound s (fun t w => ∑ i ∈ t, dirs u z w i = 0) ?_ ?_
  · intro w hw
    unfold Free at hw
    push Not at hw
    obtain ⟨t,ht,he⟩ := hw
    exact ⟨t,by simp [s,ht.ne_empty],he⟩
  exact fun t ht => one_atom u hu z t (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)

end Arithmetic
