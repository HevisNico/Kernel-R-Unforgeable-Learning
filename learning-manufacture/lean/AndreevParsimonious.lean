module

public import AndreevBitComplexity

/-! # Parsimonious reductions on encoded circuits

The polynomial cost, the output lengths, the constraints on the lists
and the bijection refer to the same program output. The restrictions can
depend on the number of wires, as in the dimension bound for equal lists.
-/

@[expose] public section
namespace Andreev.BitProgram

abbrev Target := (v p t : ℕ) → Rows (ZMod p) → Prop

def equalTarget : Target := fun v p t A =>
  Uniform p A ∧ (8*t)^2 < p ∧ t ≤ 127*(v+1)^2

def rateTarget (a b : ℕ) : Target := fun _ p t _ => t = a*p/b

variable {a b n v : ℕ} {R : Target} {f : Gates.Input → Forward.Output}

def Represents (R : Target) (g : Circuit n v) (z : Forward.Output) : Prop :=
  ∃ hp : z.1.Prime, letI : Fact z.1.Prime := ⟨hp⟩
    z.1 % 12 = 1 ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧
    ∃ A : Rows (ZMod z.1), z.2.2 = Verifier.matrix (matrixOf A) ∧ R v z.1 z.2.1 A ∧
      Nonempty ({x // g.Accept x} ≃ Witness z.2.1 A)

structure Parsimonious (R : Target) (f : Gates.Input → Forward.Output) : Prop where
  fast : Fast f
  timed : Timed f
  correct : ∀ {n v : ℕ} (g : Circuit n v), Represents R g (f (Gates.encode g))

theorem Represents.certificates {g : Circuit n v} {z : Forward.Output} (h : Represents R g z) :
    Nonempty ({x // g.Accept x} ≃ Forward.Accepted z.1 z.2.1 z.2.2) := by
  obtain ⟨hp,_,lo,hi,A,mat,_,⟨e⟩⟩ := h
  have : Fact z.1.Prime := ⟨hp⟩
  obtain ⟨cert⟩ := Forward.certificate lo hi A
  rw [mat]
  exact ⟨e.trans cert⟩

theorem Parsimonious.count (h : Parsimonious R f) (g : Circuit n v) :
    let z := f (Gates.encode g)
    Nat.card (Forward.Accepted z.1 z.2.1 z.2.2) = Nat.card {x // g.Accept x} := by
  obtain ⟨e⟩ := (h.correct g).certificates
  exact Nat.card_congr e.symm

theorem Parsimonious.decision (h : Parsimonious R f) (g : Circuit n v) :
    let z := f (Gates.encode g)
    Nonempty (Forward.Accepted z.1 z.2.1 z.2.2) ↔ ∃ x, g.Accept x := by
  obtain ⟨e⟩ := (h.correct g).certificates
  exact e.symm.nonempty_congr.trans nonempty_subtype

variable (find : OrbitSearch)
  (bound : ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p))
  (prime : ∃ c L, Tower.Estimate c L)

include find bound prime in
theorem equal_of_estimate : Parsimonious equalTarget Forward.reduce := by
  refine ⟨?_,Forward.complexity.mpr prime,?_⟩
  · obtain ⟨_,_,h⟩ := prime
    exact (both h).1
  · intro n v g
    obtain ⟨hp,hm,lo,hi,lt,size,⟨A,mat,unif,bij⟩,_⟩ := Forward.sound find bound g
    exact ⟨hp,hm,lo,hi,A,mat,⟨unif,lt,size⟩,bij⟩

include find bound prime in
theorem rate_of_estimate (ha : 0 < a) (hab : a < b) :
    Parsimonious (rateTarget a b) (Pad.reduce a b) := by
  refine ⟨?_,(Pad.complexity a b).mpr prime,?_⟩
  · obtain ⟨_,_,h⟩ := prime
    exact (both h).2 a b
  · intro n v g
    obtain ⟨hp,hm,rate,lo,hi,A,mat,bij⟩ := Pad.sound_rows find bound g ha hab
    exact ⟨hp,hm,lo,hi,A,mat,rate,bij⟩

end Andreev.BitProgram
