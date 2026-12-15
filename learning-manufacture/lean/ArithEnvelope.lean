module

public import ArithChord

/-! A reciprocal envelope on both sides of each frequency window. Its
mean grows at most linearly in the number of binary digits in the window. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
def envelope (M z : ℕ) : ℝ := 2*M/(z+1:ℝ) + 2*M/((M:ℝ)-z)

theorem envelope_pos {M z : ℕ} (h : z < M) : 0 ≤ envelope M z := by
  have he : (0:ℝ) < M-z := sub_pos.mpr (by exact_mod_cast h)
  unfold envelope; positivity

theorem envelope_bound {A t : ℝ} {M z : ℕ} (h : z < M) (hA : 0 ≤ A) (ha : A ≤ M)
    (ht : z ≤ M*t) (hu : M*t ≤ z+1) (hc : 4*min t (1-t)*A ≤ 2) :
    A ≤ envelope M z := by
  have hd : (0:ℝ) < M-z := sub_pos.mpr (by exact_mod_cast h)
  unfold envelope
  rcases le_total t (1-t) with he|he
  · rw [min_eq_left he] at hc
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ht hA,
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) M),ha,hA]
  rw [min_eq_right he] at hc
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [le_div_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_right hu hA,
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) M),ha,hA]

theorem harmonic_dyadic (l : ℕ) :
    (∑ z ∈ range (2^l), 1/((z:ℝ)+1)) ≤ (l:ℝ)+1 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.cast_succ]
    refine add_le_add ih ?_
    have he (z : ℕ) : 1/((↑(2^l+z:ℕ):ℝ)+1) ≤ 1/(↑(2^l:ℕ):ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) z])
    refine (sum_le_sum (fun z _ => he z)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self (by positivity)]

theorem envelope_sum (l : ℕ) :
    ∑ z ∈ range (2^l), envelope (2^l) z ≤ (↑(2^l:ℕ):ℝ)*(4*(l+1:ℝ)) := by
  let M := (2:ℕ)^l
  have hr : ∑ z ∈ range M, 2*M/((M:ℝ)-z) = ∑ z ∈ range M, 2*M/(z+1:ℝ) := by
    refine Eq.trans ?_ (sum_range_reflect (fun z => 2*M/(z+1:ℝ)) M)
    apply sum_congr rfl
    intro z hz
    rw [mem_range] at hz
    rw [show M-1-z = M-z-1 by omega,Nat.cast_sub (by omega : 1 ≤ M-z),Nat.cast_sub hz.le,Nat.cast_one,sub_add_cancel]
  have hs : (∑ z ∈ range M, 2*M/(z+1:ℝ)) ≤ 2*M*(l+1:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (harmonic_dyadic l) (by positivity : 0 ≤ 2*(M:ℝ))
    simpa only [mul_sum,mul_one_div] using hh
  change ∑ z ∈ range M, envelope M z ≤ (M:ℝ)*(4*(l+1:ℝ))
  simp only [envelope,sum_add_distrib,hr]
  linarith

end Arithmetic
