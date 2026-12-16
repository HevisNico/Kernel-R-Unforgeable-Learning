module

public import ExposureExceptional

/-! Circuit and branching-program descriptions with room for unused gates.
The evaluation clock also gives a total meaning to malformed descriptions. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

abbrev Wire (m s : ℕ) := Fin (2*m+s+2)
abbrev Node (s : ℕ) := Fin (s+2)
abbrev Circuit (m s : ℕ) :=
  Wire m s × (Fin s → (Bool → Bool → Bool) × Wire m s × Wire m s)
abbrev Branch (m s : ℕ) := Node s × (Fin s → Fin m × Node s × Node s)
abbrev Description (m s : ℕ) := Circuit m s ⊕ Branch m s

variable {m s : ℕ}

def descriptions (m s : ℕ) := (2*m+s+2)*(16*(2*m+s+2)^2)^s + (s+2)*(m*(s+2)^2)^s

theorem description_count (m s : ℕ) :
    Fintype.card (Description m s) = descriptions m s := by
  simp [Description,Circuit,Branch,Wire,Node,descriptions,sq]

def readWire (C : Circuit m s) (x : Word m) : ℕ → Wire m s → Bool
  | 0, i =>
    if h : i.val < m then x ⟨i.val,h⟩ else
    if h : i.val-m < m then !(x ⟨i.val-m,h⟩) else decide (i.val = 2*m+1)
  | t+1, i =>
    if h : 2*m+2 ≤ i.val then
      let g := C.2 ⟨i.val-(2*m+2),by omega⟩
      g.1 (readWire C x t g.2.1) (readWire C x t g.2.2)
    else readWire C x 0 i

def follow (B : Branch m s) (x : Word m) : ℕ → Node s → Bool
  | 0, i => decide (i.val = 1)
  | t+1, i =>
    if h : 2 ≤ i.val then
      let g := B.2 ⟨i.val-2,by omega⟩
      follow B x t (if x g.1 then g.2.1 else g.2.2)
    else decide (i.val = 1)

def predictor (D : Description m s) (x : Word m) :=
  sign (bit (match D with
  | .inl c => readWire c x s c.1
  | .inr b => follow b x s b.1))

theorem predictor_unit (D : Description m s) (x : Word m) : |predictor D x| = 1 :=
  abs_sign _

end Exposure
