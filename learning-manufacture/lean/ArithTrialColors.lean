module

public import ArithTrial

/-! Charge colouring failure only on the actual run. The number of
candidate transcripts affects the record term alone. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
namespace Interleaved
variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] {a T m r B k : ℕ}
  {ε v : ℝ} {f : (I → F) → ℝ} (D : Interleaved I Q) (out : Q × Tape Q T a → ℝ)

theorem direct (unit : ∀ s, |out s| ≤ 1) (hf : ∀ x, |f x| ≤ 1)
    (hard : Twisted m f ε) (hT : T ≤ r*B) (hb : 0 < B) (hr : 0 < r)
    (ht : 4*(r*B) ≤ (4*k+1)*Fintype.card I)
    (hv : 0 ≤ v) (hm : m+v ≤ 7*(Fintype.card I:ℝ)/(8*2^k)) :
    |𝔼 x, f x * out (D.run a T x)| ≤ failure r B v +
      (Fintype.card (Tape Q T a):ℝ)*((Fintype.card (Q × Tape Q T a):ℝ)^r * ε) := by
  let G := fun (x : I → F) (c : Fin r → Bool) => f x * D.selected out r B m c x
  let H := fun x => f x * out (D.run a T x)
  have hl (x) : |H x - 𝔼 c, G x c| ≤ failure r B v := by
    let P := D.trial (D.run a T x).2
    have hu := colors (P := P.path (r := r) B x) (B := B) (fun j => P.cap _ _ _ _)
      hb (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hv hm
    rw [Fintype.card_fin] at hu
    rw [← Fintype.expect_const (ι := Fin r → Bool) (H x),← expect_sub_distrib]
    refine (avg_abs_le _).trans ((expect_le_expect ?_).trans hu)
    intro c _
    by_cases h : keep ((D.trial (D.run a T x).2).path B x) m c
    · simp [G,H,selected,retained,h,ind,D.actual x hT,P]
    simp only [G,H,selected,retained,ite_eq_right h,mul_zero,sub_zero,P,ind,ite_eq_left h,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (unit _)
  have hh : |(𝔼 x, H x) - 𝔼 x, 𝔼 c, G x c| ≤ failure r B v := by
    rw [← expect_sub_distrib]
    exact (avg_abs_le _).trans (expect_le univ_nonempty (fun x _ => hl x))
  have hh' := abs_sub_le (𝔼 x, H x) (𝔼 x, 𝔼 c, G x c) 0
  rw [sub_zero,sub_zero] at hh'
  refine hh'.trans (add_le_add hh ?_)
  rw [expect_comm]
  exact (avg_abs_le _).trans (expect_le univ_nonempty (fun c _ => D.trials out unit hard hT c))

end Interleaved

end Arithmetic
