module

public import M2Deletion

/-! One-hot choices, consecutive binary partial sums, and unique slack bits for implications. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

abbrev Digit := Fin 9
abbrev Cell (X : Type) := X × Digit
abbrev RVar (X J : Type) := Bool ⊕ Cell X ⊕ (X × Fin 10) ⊕ J
abbrev RGate (X J I O : Type) := Unit ⊕ (X × Bool) ⊕ Cell X ⊕ J ⊕ (I × Trit) ⊕ O

structure Board (X J I O : Type) where
  src : J → Cell X
  dst : J → Cell X
  input : I → Trit → Cell X
  output : O → Trit → Cell X

namespace Board
variable {X J I O : Type} (B : Board X J I O)

def hit (w : X → Digit) (a : Cell X) : ℕ := if w a.1 = a.2 then 1 else 0

def Sat (x : I → Trit) (y : O → Trit) (w : X → Digit) :=
  (∀ j, hit w (B.src j) ≤ hit w (B.dst j)) ∧
  (∀ i z, hit w (B.input i z) = if z = x i then 1 else 0) ∧
  ∀ o, hit w (B.output o (y o)) = 1

abbrev unit : RVar X J := .inl true
abbrev zero : RVar X J := .inl false
abbrev bit (a : Cell X) : RVar X J := .inr (.inl a)
abbrev prefixBit (i : X) (t : Fin 10) : RVar X J := .inr (.inr (.inl (i,t)))
abbrev slack (j : J) : RVar X J := .inr (.inr (.inr j))

def triple (y : O → Trit) : RGate X J I O → RVar X J × RVar X J × RVar X J
  | .inl _ => (unit,zero,unit)
  | .inr (.inl (i,b)) => (prefixBit i (if b then 9 else 0),zero,.inl b)
  | .inr (.inr (.inl (i,d))) => (prefixBit i d.castSucc, bit (i,d),prefixBit i d.succ)
  | .inr (.inr (.inr (.inl j))) => (bit (B.src j),slack j,bit (B.dst j))
  | .inr (.inr (.inr (.inr (.inl (i,z))))) =>
      (bit (B.input i z),zero,if z = 0 then unit else zero)
  | .inr (.inr (.inr (.inr (.inr o)))) => (bit (B.output o (y o)),zero,unit)

def branch (y : O → Trit) : Branch (RVar X J) (RGate X J I O) :=
  ⟨unit,fun g => (B.triple y g).1,fun g => (B.triple y g).2.1,fun g => (B.triple y g).2.2⟩

def turn (x : I → Trit) : Equiv.Perm (RGate X J I O) where
  toFun
    | .inr (.inr (.inr (.inr (.inl (i,z))))) => .inr (.inr (.inr (.inr (.inl (i,z-x i)))))
    | g => g
  invFun
    | .inr (.inr (.inr (.inr (.inl (i,z))))) => .inr (.inr (.inr (.inr (.inl (i,z+x i)))))
    | g => g
  left_inv := by rintro (_|_|_|_|⟨i,z⟩|_) <;> simp
  right_inv := by rintro (_|_|_|_|⟨i,z⟩|_) <;> simp

def wired (x : I → Trit) (y : O → Trit) : Branch (RVar X J) (RGate X J I O) :=
  { B.branch y with result := fun g => (B.branch y).result (turn x g) }

structure Rules (B : Board X J I O) (x : I → Trit) (y : O → Trit) (v : RVar X J → ℕ) : Prop where
  cap : ∀ a, v a ≤ 1
  one : v unit = 1
  nil : v zero = 0
  start : ∀ i, v (prefixBit i 0) = 0
  top : ∀ i, v (prefixBit i 9) = 1
  step : ∀ i (d : Digit), v (prefixBit i d.castSucc) + v (bit (i,d)) = v (prefixBit i d.succ)
  imp : ∀ j, v (bit (B.src j)) + v (slack j) = v (bit (B.dst j))
  read : ∀ i z, v (bit (B.input i z)) = if z = x i then 1 else 0
  pin : ∀ o, v (bit (B.output o (y o))) = 1

theorem rules_iff (x : I → Trit) (y : O → Trit) (v : RVar X J → ℕ) :
    (B.wired x y).valid v ↔ Rules B x y v := by
  constructor
  · rintro ⟨cap,one,h⟩
    change v unit = 1 at one
    have z := h (.inl ())
    change v unit + v zero = v unit at z
    have nil : v zero = 0 := by omega
    refine ⟨cap,one,nil,fun i => ?_,fun i => ?_,fun i d => ?_,fun j => ?_,fun i t => ?_,fun o => ?_⟩
    · simpa [wired,branch,triple,turn,nil] using h (.inr (.inl (i,false)))
    · simpa [wired,branch,triple,turn,nil,one] using h (.inr (.inl (i,true)))
    · exact h (.inr (.inr (.inl (i,d))))
    · exact h (.inr (.inr (.inr (.inl j))))
    · have a := h (.inr (.inr (.inr (.inr (.inl (i,t))))))
      by_cases e : t = x i <;> simpa [wired,branch,triple,turn,sub_eq_zero,e,nil,one] using a
    simpa [wired,branch,triple,turn,nil,one] using h (.inr (.inr (.inr (.inr (.inr o)))))
  intro h
  refine ⟨h.cap,h.one,?_⟩
  rintro (_|⟨i,b⟩|⟨i,d⟩|j|⟨i,t⟩|o)
  · change v unit + v zero = v unit; rw [h.nil,add_zero]
  · cases b <;> simp [wired,branch,triple,turn,h.nil,h.one,h.start,h.top]
  · exact h.step i d
  · exact h.imp j
  · by_cases e : t = x i <;> simp [wired,branch,triple,turn,h.read,sub_eq_zero,e,h.one,h.nil]
  simp [wired,branch,triple,turn,h.pin,h.one,h.nil]

end Board

end ProbeBounds.Time.Deletion
