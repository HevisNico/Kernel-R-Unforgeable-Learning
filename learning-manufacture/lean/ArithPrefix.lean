module

public import ArithResidueTime

/-! Fix the high digits of an ordinary word. The resulting program on the
low digits has the same states at every elapsed time, including prefix queries. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {n j : ℕ} {Q : Type}

def notationBits (n x : ℕ) (i : Fin n) : F := bit (x.testBit i.val)

theorem low_read (x : Fin j → F) (i : Fin j) :
    bit ((MiddleBit.num (places x)).testBit i.val) = x i := by
  have he : (MiddleBit.num (places x)).testBit i.val = true ↔ x i ≠ 0 := by
    rw [MiddleBit.num_bit]
    simp [places,Fin.val_inj]
  rcases cases_bit (x i) with h|h
  · have hh : (MiddleBit.num (places x)).testBit i.val = false := by
      exact Bool.eq_false_iff.mpr fun e => (he.mp e) h
    rw [hh,h]
    decide
  rw [he.mpr (by simp [h]),h]
  decide

def indexWord (j : ℕ) : (Fin j → F) ≃ Fin (2^j) :=
  Equiv.ofBijective (fun x => ⟨MiddleBit.num (places x),places_lt x⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_fin]⟩
    intro x y he
    have hh : MiddleBit.num (places x) = MiddleBit.num (places y) := congrArg Fin.val he
    funext i
    rw [← low_read x i,← low_read y i,hh])

def fixPrefix (P : Program (Fin n) F Q) (hj : 0 < j) (d : ℕ) : Program (Fin j) F Q where
  start := P.start
  query t q := if h : (P.query t q).val < j then ⟨_,h⟩ else ⟨0,hj⟩
  step t q u := P.step t q (if (P.query t q).val < j then u
    else bit (d.testBit ((P.query t q).val-j)))

theorem prefix_state (P : Program (Fin n) F Q) (hj : 0 < j) (d : ℕ)
    (x : Fin j → F) (T : ℕ) :
    P.state (notationBits n (2^j*d+(indexWord j x).val)) T =
      (fixPrefix P hj d).state x T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [Program.state,Program.state,ih]
    let q := (fixPrefix P hj d).state x t
    change P.step t q (notationBits _ _ (P.query t q)) =
      (fixPrefix P hj d).step t q (x ((fixPrefix P hj d).query t q))
    rw [notationBits,Nat.testBit_two_pow_mul_add _ (indexWord j x).isLt]
    by_cases h : (P.query t q).val < j
    · simp only [fixPrefix,dite_eq_left h,ite_eq_left h]
      exact congrArg (P.step t q) (low_read x ⟨_,h⟩)
    simp only [fixPrefix,dite_eq_right h,ite_eq_right h]

end Arithmetic
