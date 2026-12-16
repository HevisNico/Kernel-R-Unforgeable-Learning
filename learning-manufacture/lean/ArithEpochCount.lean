module

public import ArithEpochColors

/-! Record the duration only once per epoch. Every interior cut stores
the state or a rejection, so the clock does not inflate the block width. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
namespace Epochs
variable {Q : Type} [Fintype Q] {e S T r b : ℕ}

theorem count_le (hs : 0 < S) (hr : 0 < r) (hw : Fintype.card Q ≤ 2^S)
    (ht : T+1 ≤ 2^(2*(S*r))) :
    count Q e T r ≤ 2^(5*(S*r)*e) := by
  have hh : Fintype.card (History Q e T) ≤ 2^(3*(S*r)*e) := by
    simp only [History,Exit,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    refine (Nat.mul_le_mul ht hw).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.le_mul_of_pos_right S hr
    omega
  have hc : Fintype.card (Cuts Q e r) ≤ 2^(2*(S*r)*e) := by
    have hu : Fintype.card Q+1 ≤ 2^(2*S) := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (by omega : S+1 ≤ 2*S))
      rw [pow_succ]
      have := Nat.two_pow_pos S
      omega
    have he : Fintype.card (Cuts Q e r) = ((Fintype.card Q+1)^r)^e := by
      simp [Cuts,Program.Record]
    rw [he,← mul_assoc 2 S r,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hu _) _
  refine (Nat.mul_le_mul hh hc).trans_eq ?_
  rw [← pow_add]
  congr 1
  ring

theorem cost (hs : 0 < S) (hr : 0 < r) (hw : Fintype.card Q ≤ 2^S)
    (ht : T+1 ≤ 2^(2*(S*r))) (hb : 2*(5*(S*r)*e) ≤ b) :
    (count Q e T r:ℝ)*(1/2^b) ≤ 1/Real.sqrt ((2:ℝ)^b) := by
  have hh := states (count_le (e := e) hs hr hw ht) (r := 1) (b := b) (by rwa [mul_one])
  rwa [pow_one] at hh

end Epochs

end Arithmetic
