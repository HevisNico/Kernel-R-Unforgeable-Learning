module

public import ArithSubspace
public import Mathlib.LinearAlgebra.Lagrange

/-! Compare the leading coefficient in Lagrange interpolation on a binary
subspace. All node denominators are the same product of nonzero shifts. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open scoped symmDiff
open Polynomial
variable {E I : Type} [Field E] [Algebra F E] [DecidableEq I] {s : Finset I} {h : I → E}

omit [Algebra F E] in
theorem disc_nonzero (hh : ∀ t ∈ s.powerset, t.Nonempty → (∑ i ∈ t, h i) ≠ 0) :
    disc s h ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro t ht
  split
  · exact one_ne_zero
  next he => exact hh t ht (nonempty_iff_ne_empty.mpr he)

theorem denominator (x : E) (t : Finset I) (ht : t ∈ s.powerset) :
    (∏ u ∈ s.powerset.erase t, ((x + ∑ j ∈ t, h j) - (x + ∑ j ∈ u, h j))) =
      disc s h := by
  let f := fun u : Finset I => if u = ∅ then (1:E) else ∑ i ∈ u, h i
  have he (u) (hu : u ∈ s.powerset) : t ∆ u ∈ s.powerset := by
    apply mem_powerset.mpr
    intro i hi
    rcases mem_symmDiff.mp hi with a|a
    · exact mem_powerset.mp ht a.1
    exact mem_powerset.mp hu a.1
  have hp : (∏ u ∈ s.powerset, f (t ∆ u)) = disc s h := by
    apply prod_bij' (fun u _ => t ∆ u) (fun u _ => t ∆ u) he he
    · intro u _; simp
    · intro u _; simp
    exact fun _ _ => rfl
  rw [← hp,← mul_prod_erase _ _ ht,show f (t ∆ t) = 1 by simp [f],one_mul]
  apply prod_congr rfl
  intro u hu
  have hn : t ∆ u ≠ ∅ := by
    intro hn
    exact (mem_erase.mp hu).1 ((symmDiff_eq_bot.mp hn).symm)
  simp [f,hn,subset_sum]

theorem top_difference (x : E) (hd : disc s h ≠ 0) :
    (∑ t ∈ s.powerset, (x + ∑ j ∈ t, h j)^(2^s.card-1)) = disc s h := by
  let v := fun t : Finset I => x + ∑ j ∈ t, h j
  have hv : Set.InjOn v s.powerset := by
    intro t ht u hu e
    by_contra hn
    apply hd
    rw [← denominator x t ht]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hn,hu⟩) (sub_eq_zero.mpr e)
  have he : (#s.powerset : WithBot ℕ) = (X^(2^s.card-1) : E[X]).degree + 1 := by
    rw [degree_X_pow,card_powerset]
    norm_cast
    exact (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm
  have hh := Lagrange.leadingCoeff_eq_sum hv he
  rw [leadingCoeff_X_pow] at hh
  have hu : (1:E) = (∑ t ∈ s.powerset, (v t)^(2^s.card-1))/disc s h := by
    rw [Finset.sum_div]
    refine hh.trans (sum_congr rfl ?_)
    intro t ht
    rw [eval_pow,eval_X]
    exact congrArg (fun a => (v t)^(2^s.card-1)/a) (denominator x t ht)
  simpa only [one_mul,v] using (eq_div_iff hd).mp hu |>.symm

end Arithmetic
