module

public import ExposureSizeBudget

/-! Interpret a suffix on the actual bits of a face. Toggling its origin
translates the input layout and keeps the residual coordinates in physical order. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I Y J : Type} [DecidableEq I] {m e : ℕ}

def toggle (t : Bits J) : Bits J ≃ Bits J :=
  Function.Involutive.toPerm (fun z i => xor (t i) (z i))
    (fun z => by funext i; simp)

def inside (s : Finset I) (x : Bits I) : Bits ↥s := fun i => x i.val

def writeBits (s : Finset I) (x : Bits I) (z : Bits ↥s) : Bits I :=
  fun i => if hi : i ∈ s then z ⟨i,hi⟩ else x i

def actualRow (f : Bits I → Y) (s : Finset I) (hs : s.card = m+e)
    (l : Layout m e) (x : Bits I) : Word m → Y :=
  let a := (orderBits (m := m) (e := e) s hs).trans l
  row a (fun z => f (writeBits s x z)) (a (inside s x)).1

theorem row_shift (f : Bits I → Y) (s : Finset I) (hs : s.card = m+e)
    (l : Layout m e) (x : Bits I) (z : Bits ↥s) :
    let a := ((toggle (inside s x)).trans (orderBits (m := m) (e := e) s hs)).trans l
    actualRow f s hs l (shift s x z) = row a (table f s x) (a z).1 := by
  have he : inside s (shift s x z) = toggle (inside s x) z := by
    funext i
    simp [inside,shift,toggle]
  have hw (v) : writeBits s (shift s x z) v = shift s x ((toggle (inside s x)).symm v) := by
    funext i
    by_cases h : i ∈ s <;> simp [writeBits,shift,toggle,inside,h]
  simp only [actualRow,he,hw,Equiv.trans_apply]
  rfl

theorem actualRow_eq (f : Bits I → Y) {s t : Finset I} (h : s = t)
    (hs : s.card = m+e) (ht : t.card = m+e) (l : Layout m e) (x : Bits I) :
    actualRow f s hs l x = actualRow f t ht l x := by
  subst t
  rfl

end Exposure
