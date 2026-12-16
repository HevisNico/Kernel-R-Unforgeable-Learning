module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Field.ZMod

/-! # Signed triples for the graph-containment reduction, Section 3

A wire can be reused. Negations are signs, constants use the reference wire
and conjunction uses a signed disjunction. The reference is kept separate
from the numbered wires. In particular no input is dropped when it is unused.
-/

@[expose] public section
namespace Andreev

abbrev Bits (v : ℕ) := Fin v → Bool

variable {n v : ℕ}

structure Lit (v : ℕ) where
  wire : Option (Fin v)
  negated : Bool

def refLit : Lit v := ⟨none, false⟩
def newWire : Lit (v + 1) := ⟨some 0, false⟩
def Lit.flip (a : Lit v) : Lit v := { a with negated := !a.negated }
def Lit.shift (a : Lit v) : Lit (v + 1) := ⟨a.wire.map Fin.succ, a.negated⟩

def Lit.val (a : Lit v) (r : Bool) (x : Bits v) : Bool :=
  let b := match a.wire with
    | none => r
    | some i => x i
  if a.negated then !b else b

@[simp] theorem Lit.val_flip (a : Lit v) (r : Bool) (x : Bits v) :
    a.flip.val r x = !(a.val r x) := by
  rcases a with ⟨i, s⟩
  cases s <;> simp [Lit.val, Lit.flip]

@[simp] theorem Lit.val_shift (a : Lit v) (r : Bool) (x : Bits (v + 1)) :
    a.shift.val r x = a.val r (Fin.tail x) := by
  rcases a with ⟨_ | i, s⟩ <;> rfl

theorem Lit.complement (a : Lit v) (r : Bool) (x : Bits v) :
    a.val (!r) (fun i => !(x i)) = !(a.val r x) := by
  rcases a with ⟨_ | i, s⟩ <;> cases s <;> rfl

structure Triple (v : ℕ) where
  a : Lit v
  b : Lit v
  c : Lit v

def NAE (a b c : Bool) : Prop := a ≠ b ∨ b ≠ c

def Triple.Pass (t : Triple v) (r : Bool) (x : Bits v) : Prop :=
  NAE (t.a.val r x) (t.b.val r x) (t.c.val r x)

def Triple.shift (t : Triple v) : Triple (v + 1) := ⟨t.a.shift, t.b.shift, t.c.shift⟩

def Holds (F : List (Triple v)) (r : Bool) (x : Bits v) : Prop :=
  ∀ t ∈ F, t.Pass r x

theorem complement_iff (F : List (Triple v)) (r : Bool) (x : Bits v) :
    Holds F (!r) (fun i => !(x i)) ↔ Holds F r x := by
  simp [Holds, Triple.Pass, Lit.complement, NAE]

/-- One oriented representative per complementary pair. -/
abbrev Solutions (F : List (Triple v)) := {x : Bits v // Holds F false x}

def sign (b : Bool) : ZMod 3 := if b then 1 else -1

theorem trit_iff (a b c : Bool) :
    NAE a b c ↔ sign a + sign b + sign c ≠ 0 := by
  cases a <;> cases b <;> cases c <;> unfold NAE sign <;> decide

theorem or_iff (a b z : Bool) :
    NAE a b (!z) ∧ NAE (!a) z false ∧ NAE (!b) z false ↔ z = (a || b) := by
  cases a <;> cases b <;> cases z <;> unfold NAE <;> decide

/-- Fan-in two circuits in topological order, with the most recent wire at zero. -/
inductive Net (n : ℕ) : ℕ → Type
  | inputs : Net n n
  | gate {v : ℕ} (prev : Net n v) (a b : Lit v) : Net n (v + 1)

namespace Net

def run : {v : ℕ} → Net n v → Bits n → Bits v
  | _, inputs, x => x
  | _, gate c a b, x =>
    let y := c.run x
    Fin.cons (a.val false y || b.val false y) y

def read : {v : ℕ} → Net n v → Bits v → Bits n
  | _, inputs, x => x
  | _, gate c _ _, x => c.read (Fin.tail x)

def triples : {v : ℕ} → Net n v → List (Triple v)
  | _, inputs => []
  | _, gate c a b =>
    ⟨a.shift, b.shift, newWire.flip⟩ ::
    ⟨a.shift.flip, newWire, refLit⟩ ::
    ⟨b.shift.flip, newWire, refLit⟩ :: c.triples.map Triple.shift

theorem size (c : Net n v) : c.triples.length + 3 * n = 3 * v := by
  induction c with
  | inputs => simp [triples]
  | gate c _ _ ih => simp only [triples, List.length_cons, List.length_map]; omega

theorem read_run (c : Net n v) (x : Bits n) : c.read (c.run x) = x := by
  induction c with
  | inputs => rfl
  | gate c a b ih => simp [run, read, ih]

theorem gate_iff (c : Net n v) (a b : Lit v) (z : Bits (v+1)) :
    Holds (gate c a b).triples false z ↔
      z 0 = (a.val false (Fin.tail z) || b.val false (Fin.tail z)) ∧
      Holds c.triples false (Fin.tail z) := by
  have e : ∀ t : Triple v, t.shift.Pass false z ↔ t.Pass false (Fin.tail z) := by
    intro t
    simp [Triple.shift, Triple.Pass]
  simp only [triples, Holds, List.forall_mem_cons, List.forall_mem_map, e]
  rw [← or_iff, and_assoc, and_assoc]
  simp only [Triple.Pass, Lit.val_flip, Lit.val_shift]
  rfl

theorem run_holds (c : Net n v) (x : Bits n) : Holds c.triples false (c.run x) := by
  induction c with
  | inputs => simp [Holds, triples]
  | gate c a b ih => rw [gate_iff]; simp [run, ih]

theorem unique (c : Net n v) (y : Bits v) (h : Holds c.triples false y) :
    c.run (c.read y) = y := by
  induction c with
  | inputs => rfl
  | gate c a b ih =>
    obtain ⟨hz, hy⟩ := (gate_iff c a b y).mp h
    simp only [run, read, ih _ hy, ← hz, Fin.cons_self_tail]

end Net

structure Circuit (n v : ℕ) where
  net : Net n v
  out : Lit v

def Circuit.formula (c : Circuit n v) : List (Triple v) :=
  ⟨refLit, refLit, c.out⟩ :: c.net.triples

def Circuit.Accept (c : Circuit n v) (x : Bits n) : Prop :=
  c.out.val false (c.net.run x) = true

theorem Circuit.length (c : Circuit n v) :
    c.formula.length + 3 * n = 3 * v + 1 := by
  have h := c.net.size
  simp only [formula, List.length_cons]
  omega

theorem Circuit.holds_iff (c : Circuit n v) (y : Bits v) :
    Holds c.formula false y ↔ c.out.val false y = true ∧ Holds c.net.triples false y := by
  simp only [formula, Holds, List.forall_mem_cons]
  change NAE false false _ ∧ _ ↔ _
  cases c.out.val false y <;> simp [NAE]

/-- The extra output constraint selects the accepting runs. The inverse reads
all original inputs, even when some have no outgoing edge. -/
def Circuit.solutionEquiv (c : Circuit n v) : {x // c.Accept x} ≃ Solutions c.formula where
  toFun x := ⟨c.net.run x, (c.holds_iff _).mpr ⟨x.property, c.net.run_holds x⟩⟩
  invFun y := ⟨c.net.read y, by
    obtain ⟨ho, hy⟩ := (c.holds_iff y).mp y.property
    unfold Accept
    rw [c.net.unique y hy]
    exact ho⟩
  left_inv x := Subtype.ext (c.net.read_run x)
  right_inv y := Subtype.ext (c.net.unique y ((c.holds_iff y).mp y.property).2)

end Andreev
