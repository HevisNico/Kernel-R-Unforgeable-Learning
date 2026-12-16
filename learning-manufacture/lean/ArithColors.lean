module

public import ArithMissed

/-! The count of missed positions remains large with high probability on
each fixed execution. The slack allows the final block to be padded. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {J I : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : J → Finset I} {B k m : ℕ}

theorem missed_lower (cap : ∀ j, (P j).card ≤ B)
    (ht : 4*(Fintype.card J*B) ≤ (4*k+1)*Fintype.card I) (b : Bool) :
    7*(Fintype.card I:ℝ)/(8*2^k) ≤ 𝔼 c, ((missed P b c).card:ℝ) := by
  have he : ∑ i, ((visits P i).card:ℝ) ≤ (Fintype.card J:ℝ)*B := by
    have hh (i : I) : ((visits P i).card:ℝ) = ∑ j, if i ∈ P j then (1:ℝ) else 0 := by
      rw [← sum_filter]; simp [visits]
    simp_rw [hh]
    rw [sum_comm]
    have hu (j : J) : ∑ i, (if i ∈ P j then (1:ℝ) else 0) ≤ B := by
      rw [← sum_filter]; simpa using cap j
    simpa using sum_le_sum (s := univ) (fun j _ => hu j)
  have hc : 4*((Fintype.card J:ℝ)*B) ≤ (4*k+1)*(Fintype.card I:ℝ) := by exact_mod_cast ht
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i _ => tangent (visits P i).card k)
  rw [← mul_sum,sum_add_distrib] at hs
  simp only [div_eq_mul_inv] at hs
  rw [← sum_mul,sum_sub_distrib,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul] at hs
  rw [missed_mean,div_le_iff₀ (by positivity)]
  simp only [div_eq_mul_inv]
  linarith only [he,hc,hs]

def failure (r B : ℕ) (v : ℝ) := 2*Real.exp (-(2*v^2)/(r*(B:ℝ)^2))

theorem colors (cap : ∀ j, (P j).card ≤ B) (hb : 0 < B) (hj : 0 < Fintype.card J)
    (ht : 4*(Fintype.card J*B) ≤ (4*k+1)*Fintype.card I)
    {v : ℝ} (hv : 0 ≤ v) (hm : m+v ≤ 7*(Fintype.card I:ℝ)/(8*2^k)) :
    Exposure.prob (fun c => ¬keep P m c) ≤ failure (Fintype.card J) B v := by
  have hh (b) := differences (missed_change cap b) (by exact_mod_cast hb) hj hv
    (hm.trans (missed_lower cap ht b))
  have he := union_bound (univ : Finset Bool)
    (fun b c => ((missed P b c).card:ℝ) < m) (q := fun c => ¬keep P m c)
    (by
      intro c h
      by_cases ht : m ≤ (missed P true c).card
      · exact ⟨false,mem_univ _,by exact_mod_cast lt_of_not_ge (fun he => h ⟨ht,he⟩)⟩
      exact ⟨true,mem_univ _,by exact_mod_cast lt_of_not_ge ht⟩)
    (fun b _ => hh b)
  simpa only [failure,card_univ,Fintype.card_bool,Nat.cast_ofNat] using he

end Arithmetic
