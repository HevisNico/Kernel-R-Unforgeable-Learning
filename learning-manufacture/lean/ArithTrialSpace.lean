module

public import ArithTranscript

/-! The ceiling of three binary logarithms is the binary ceiling
logarithm of the cube. One transcript is charged at the output and
one is carried by the bit simulator. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {Q : Type} [Fintype Q] {a T n S k : ℕ}

def budget (n S a : ℕ) := S + a*(S + Nat.clog 2 ((n+2)^3) + 3)

theorem slots_le : a ≤ budget n S a := by
  unfold budget
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_left _ _)

theorem clock_le (hs : 0 < S) (hn : 2^(70*k)*S ≤ n) (ht : T ≤ k*n) :
    T ≤ (n+2)^3 := by
  have he := (Nat.le_mul_of_pos_right _ hs).trans hn
  have hl := Nat.lt_two_pow_self (n := 70*k)
  refine ht.trans ((Nat.mul_le_mul (by omega : k ≤ n+2) (by omega : n ≤ n+2)).trans ?_)
  rw [← sq]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem space (hq : Fintype.card Q ≤ 2^S) (ht : T ≤ (n+2)^3) :
    Fintype.card (Tape Q T a) * Fintype.card (Q × Tape Q T a) ≤ 2^(2*budget n S a) := by
  let L := Nat.clog 2 ((n+2)^3)
  have he : T ≤ 2^L := ht.trans (Nat.le_pow_clog (by decide) _)
  have hw : Fintype.card (Tape Q T a) ≤ 2^(a*(S+L+3)) := by
    refine tape_card.trans ?_
    rw [mul_comm a,pow_mul]
    apply Nat.pow_le_pow_left
    have hh := Nat.mul_le_mul he (Nat.mul_le_mul_right 2 hq)
    rw [← mul_assoc (2^L),← pow_add,add_comm L] at hh
    rw [pow_add]
    have h := Nat.two_pow_pos (S+L)
    omega
  rw [two_mul,pow_add,Fintype.card_prod]
  apply Nat.mul_le_mul
  · exact hw.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  unfold budget
  rw [pow_add]
  exact Nat.mul_le_mul hq hw

end Interleaved

end Arithmetic
