module

public import M2Table

/-! Compile a bounded fan-in ternary computation to finite tables with forced internal choices. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

def digits : Digit ≃ Trit × Trit := Fintype.equivOfCardEq (by
  simp [Digit,Trit,ZMod.card])

def code (a : Trit) := digits.symm (a,0)

theorem code_inj : Function.Injective code := fun _ _ h =>
  congrArg Prod.fst (digits.symm.injective h)

abbrev Word (q n : ℕ) := Fin n → ZMod q

structure Network (q n : ℕ) (W R : Type) where
  input : Fin n → W
  output : W
  left : R → W
  right : R → W
  dest : R → W
  op : R → ZMod q → ZMod q → ZMod q

namespace Network
variable {q n : ℕ} {W R : Type} (C : Network q n W R)

def Holds (x : Word q n) (w : W → ZMod q) :=
  (∀ i, w (C.input i) = x i) ∧
  ∀ r, w (C.dest r) = C.op r (w (C.left r)) (w (C.right r))

def Computes (f : Word q n → ZMod q) := ∀ x, ∃ w, C.Holds x w ∧
  w C.output = f x ∧ ∀ u, C.Holds x u → u = w

end Network

abbrev Circuit (n : ℕ) (W R : Type) := Network 3 n W R

namespace Circuit
variable {n : ℕ} {W R : Type} (C : Circuit n W R)

abbrev Test (W R : Type) := (W ⊕ R × Option Bool) × Digit

def origin : Test W R → Cell (W ⊕ R)
  | (.inl w,d) => (.inl w,d)
  | (.inr (r,_),d) => (.inr r,d)

def target : Test W R → W × Trit
  | (.inl w,d) => (w,(digits d).1)
  | (.inr (r,none),d) => (C.dest r,C.op r (digits d).1 (digits d).2)
  | (.inr (r,some true),d) => (C.left r,(digits d).1)
  | (.inr (r,some false),d) => (C.right r,(digits d).2)

def destCell (j : Test W R) : Cell (W ⊕ R) := (.inl (C.target j).1,code (C.target j).2)

def choices (w : W → Trit) : W ⊕ R → Digit
  | .inl v => code (w v)
  | .inr r => digits.symm (w (C.left r),w (C.right r))

theorem implies {w : W → Trit} {x : Vec n} (h : C.Holds x w) (j : Test W R) :
    Board.hit (C.choices w) (origin j) ≤ Board.hit (C.choices w) (C.destCell j) := by
  suffices a : C.choices w (origin j).1 = (origin j).2 →
      w (C.target j).1 = (C.target j).2 by
    unfold Board.hit
    split
    next e =>
      change 1 ≤ if code (w (C.target j).1) = code (C.target j).2 then 1 else 0
      rw [a e,ite_eq_left rfl]
    exact Nat.zero_le _
  rcases j with ⟨i|⟨r,_|(_|_)⟩,d⟩ <;> simp only [origin,choices] <;> rintro rfl <;>
    simp [target,code,h.2]

theorem selected {v : W ⊕ R → Digit}
    (h : ∀ j, Board.hit v (origin j) ≤ Board.hit v (C.destCell j)) (j : Test W R)
    (e : v (origin j).1 = (origin j).2) :
    v (.inl (C.target j).1) = code (C.target j).2 := by
  by_contra ne
  have a := h j
  simp [Board.hit,destCell,e,ne] at a

def readWire (v : W ⊕ R → Digit) (w : W) := (digits (v (.inl w))).1

theorem extract {v : W ⊕ R → Digit}
    (h : ∀ j, Board.hit v (origin j) ≤ Board.hit v (C.destCell j)) :
    v = C.choices (readWire v) ∧
    ∀ r, readWire v (C.dest r) = C.op r (readWire v (C.left r)) (readWire v (C.right r)) := by
  have wire (i : W) : v (.inl i) = code (readWire v i) :=
    C.selected h (.inl i,v (.inl i)) rfl
  have get (r : R) (b : Option Bool) :
      readWire v (C.target (.inr (r,b),v (.inr r))).1 =
      (C.target (.inr (r,b),v (.inr r))).2 :=
    code_inj ((wire _).symm.trans (C.selected h (.inr (r,b),v (.inr r)) rfl))
  have a (r : R) : readWire v (C.left r) = (digits (v (.inr r))).1 := get r (some true)
  have b (r : R) : readWire v (C.right r) = (digits (v (.inr r))).2 := get r (some false)
  constructor
  · funext i
    rcases i with i|r
    · exact wire i
    rw [choices,a,b,Prod.mk.eta,Equiv.symm_apply_apply]
  intro r
  rw [a,b]
  exact get r none

end Circuit

end ProbeBounds.Time.Deletion
