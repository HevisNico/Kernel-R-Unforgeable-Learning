import Std

/-! # The binary square at first contact and return

Words use the order O,A,B,C for vertices and OA,AB,BC,CO for edges.
The complete invariant theorem is written for the coordinatewise XOR
difference of two records. No cell or sensor assumptions are used here.
-/

namespace FramePrism

abbrev Word4 := Bool × Bool × Bool × Bool

def bitSum (a b : Bool) : Bool := if a then !b else b

def plus4 : Word4 → Word4 → Word4
  | (a,b,c,d), (e,f,g,h) => (bitSum a e, bitSum b f, bitSum c g, bitSum d h)

def edges : Word4 → Word4
  | (a,b,c,d) => (bitSum a b, bitSum b c, bitSum c d, bitSum d a)

def parity4 : Word4 → Bool
  | (a,b,c,d) => bitSum (bitSum (bitSum a b) c) d

def uniform4 (a : Bool) : Word4 := (a,a,a,a)

def alongPath : Word4 → Word4
  | (a,b,c,_) => (false,a,bitSum a b,bitSum (bitSum a b) c)

theorem constant_iff (x : Word4) :
    edges x = uniform4 false ↔ x = uniform4 x.1 := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem boundary_even (x : Word4) : parity4 (edges x) = false := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem integrate (x : Word4) : parity4 x = false → edges (alongPath x) = x := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Fitting the transport to the data keeps exactly the parity constraint. -/
theorem adjustable (x : Word4) : parity4 x = false ↔ ∃ z, x = edges z := by
  constructor
  · intro hx
    exact ⟨alongPath x, (integrate x hx).symm⟩
  · rintro ⟨z, rfl⟩
    exact boundary_even z

theorem cancelBit (a b : Bool) : bitSum a (bitSum a b) = b := by
  cases a <;> cases b <;> decide

theorem cancel4 (x y : Word4) : plus4 x (plus4 x y) = y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  exact Prod.ext (cancelBit a e)
    (Prod.ext (cancelBit b f) (Prod.ext (cancelBit c g) (cancelBit d h)))

theorem exchangeBits (a b c d : Bool) :
    bitSum (bitSum a b) (bitSum c d) = bitSum (bitSum a c) (bitSum b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem linear4 (x y : Word4) :
    edges (plus4 x y) = plus4 (edges x) (edges y) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  exact Prod.ext (exchangeBits a e b f) (Prod.ext (exchangeBits b f c g)
    (Prod.ext (exchangeBits c g d h) (exchangeBits d h a e)))

/-- x,y,z are differences of initial signs, return signs and transports.
The left side says that the initial parity and all four discrepancies agree.
The right side gives relabellings on the two layers of the prism. -/
theorem complete4 (x y z : Word4) :
    (parity4 x = false ∧ y = plus4 x (edges z)) ↔
      ∃ a b, x = edges a ∧ y = edges b ∧ z = plus4 a b := by
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨alongPath x, plus4 (alongPath x) z, (integrate x hx).symm, ?_,
      (cancel4 (alongPath x) z).symm⟩
    rw [linear4, integrate x hx]
    exact hy
  · rintro ⟨a,b,rfl,rfl,rfl⟩
    exact ⟨boundary_even a, by rw [linear4, cancel4]⟩

end FramePrism
