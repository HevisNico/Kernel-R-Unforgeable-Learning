module

public import ArithPowerTime
public import MiddleBitWords

/-! Low-bit-first binary encoding into a larger residue ring.
XOR is an additive translation on each cell with the affected digits fixed. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p n : ℕ}

def places (x : Fin n → F) : Finset ℕ :=
  (univ.filter fun i => x i ≠ 0).image Fin.val

theorem places_lt (x : Fin n → F) : MiddleBit.num (places x) < 2^n := by
  apply MiddleBit.num_lt
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr j.isLt

def encode (p : ℕ) (x : Fin n → F) : ZMod p := MiddleBit.num (places x)

theorem encode_injective [NeZero p] (hp : 2^n < p) :
    Function.Injective (encode (n := n) p) := by
  intro x y he
  have hh := congrArg ZMod.val he
  unfold encode at hh
  rw [ZMod.val_natCast_of_lt ((places_lt x).trans hp),
    ZMod.val_natCast_of_lt ((places_lt y).trans hp)] at hh
  have h := MiddleBit.num_inj hh
  funext i
  have hi (z : Fin n → F) : i.val ∈ places z ↔ z i ≠ 0 := by
    simp [places,Fin.val_inj]
  have hz := (hi x).symm.trans ((show i.val ∈ places x ↔ i.val ∈ places y by rw [h]).trans (hi y))
  rcases cases_bit (x i) with e|e <;> rcases cases_bit (y i) with f|f <;> simp [e,f] at hz ⊢

theorem encode_sum (p : ℕ) (x : Fin n → F) :
    encode p x = ∑ i, if x i ≠ 0 then (2:ZMod p)^i.val else 0 := by
  rw [encode,MiddleBit.num,places,sum_image (Fin.val_injective.injOn),sum_filter]
  push_cast
  rfl

theorem encode_shift {s : Finset (Fin n)} {x y v : Fin n → F}
    (hv : ∀ i ∉ s, v i = 0) (he : ∀ i ∈ s, x i = y i) :
    encode p (x+v)-encode p x = encode p (y+v)-encode p y := by
  simp only [encode_sum,← sum_sub_distrib,Pi.add_apply]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [he i hi]
  simp [hv i hi]

end Arithmetic
