module

public import AndreevRows
public import AndreevRate
public import AndreevVerifier

/-! # The two finite reductions with their explicit outstanding inputs

Both statements use the same local construction. It provides field
parameters, control and clause positions, ranks, and identities relating
the three families of field tests to their equations. It supplies neither
a target matrix nor a witness correspondence. Bounds for the nonzero
search modes and the existence of all the local data remain to be proved.

The conclusions include bounds on output size, exact witness counts and
Boolean verification. They do not assert polynomial-time construction.
-/

@[expose] public section
namespace Andreev

variable {a b c L n v : ℕ}

/-- The field search still to be supplied for the reduction of triples. -/
def LocalConstruction : Prop :=
  ∀ {w : ℕ} (G : List (Triple w)) {d k p : ℕ} [NeZero d] [Fact p.Prime],
    Parameters (w+1) G.length d k p → Nonempty (LocalData G d (ZMod p))

theorem LocalConstruction.realizations (build : LocalConstruction)
    {w : ℕ} (G : List (Triple w)) {d k p : ℕ} [NeZero d] [hp : Fact p.Prime]
    (params : Parameters (w+1) G.length d k p) : Nonempty (Realization G d (ZMod p)) := by
  obtain ⟨o⟩ := build G params
  have hm := params.mod_twelve hp.out
  have hl := hp.out.one_lt
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro he
    have e : ((2 : ℕ) : ZMod p) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp e)
    omega
  exact ⟨o.realize h₂ (minus_one_square h₂ (by rw [ZMod.card]; omega))⟩

/-- Boolean-matrix version of the finite part of Theorem 1. -/
theorem equal_lists (primes : PrimeBound c L)
    (bound : ∀ (p : ℕ) [Fact p.Prime], QuadraticBound (ZMod p))
    (build : LocalConstruction) (circuit : Circuit n v) :
    ∃ (p t : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
      ∃ Y : Matrix p, p % 12 = 1 ∧ Uniform p (marked Y) ∧ 1 ≤ t ∧ t ≤ p ∧
        t ≤ 127 * (v + 1) ^ 2 ∧ p ≤ c * ((3888 * (v + 1) ^ 3) ^ 2) ^ L ∧
        (Nonempty (Witness t (marked Y)) ↔ ∃ x, circuit.Accept x) ∧
        Nat.card (Witness t (marked Y)) = Nat.card {x // circuit.Accept x} ∧
        Nat.card {w : Words t p // verify Y w = true} = Nat.card {x // circuit.Accept x} ∧
        Nonempty ({x // circuit.Accept x} ≃ Witness t (marked Y)) := by
  have reduce : TripleReduction := triple_reduction_of_realization bound build.realizations
  obtain ⟨p, t, hp, A, hm, hy, lo, hi, dimBound, fieldBound, iffSat, count, bij⟩ :=
    equal_lists_of_triples primes reduce circuit
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, t, hp, matrixOf A, hm, ?_⟩
  rw [marked_matrixOf]
  exact ⟨hy, lo, hi, dimBound, fieldBound, iffSat, count,
    (certificate_count lo A).trans count, bij⟩

/-- Boolean-matrix version of the finite part of Theorem 2. -/
theorem rational_rate (ha : 0 < a) (hab : a < b) (primes : PrimeBound c L)
    (bound : ∀ (p : ℕ) [Fact p.Prime], QuadraticBound (ZMod p))
    (build : LocalConstruction) (circuit : Circuit n v) :
    ∃ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
      ∃ Y : Matrix p, p ≤ c * ((3888 * (v + b + 1) ^ 3) ^ 2) ^ L ∧
        1 ≤ a * p / b ∧ a * p / b ≤ p ∧
        (Nonempty (Witness (a * p / b) (marked Y)) ↔ ∃ x, circuit.Accept x) ∧
        Nat.card (Witness (a * p / b) (marked Y)) = Nat.card {x // circuit.Accept x} ∧
        Nat.card {w : Words (a * p / b) p // verify Y w = true} = Nat.card {x // circuit.Accept x} ∧
        Nonempty ({x // circuit.Accept x} ≃ Witness (a * p / b) (marked Y)) := by
  obtain ⟨p, hp, A, size, lo, hi, iffSat, count, bij⟩ :=
    fixed_rate ha hab primes bound build.realizations circuit
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, matrixOf A, size, lo, hi, ?_⟩
  rw [marked_matrixOf]
  exact ⟨iffSat, count, (certificate_count lo A).trans count, bij⟩

end Andreev
