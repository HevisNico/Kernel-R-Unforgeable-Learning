module

public import AndreevCircuit
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum

/-! # Binary control equations and ternary clause tests, Sections 5 to 8

A row-span certificate writes each elementary difference in a block
as a combination of differences between rotated control rows. The
auxiliary matrix has one root row and one control row per variable.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Finset

abbrev Var (v : ℕ) := Option (Fin v)
abbrev Choice (v : ℕ) := Var v → Bool
abbrev Copies (v D : ℕ) := Var v → Fin D → Bool
abbrev Aux (v : ℕ) := Var v ⊕ Var v
abbrev Vector (v : ℕ) := Aux v → ZMod 2

variable {v D : ℕ}

def repeatBits (b : Choice v) : Copies v D := fun i _ => b i
def first [NeZero D] (z : Copies v D) : Choice v := fun i => z i 0
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_inj : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> simp [bit]

def Lit.coeff (a : Lit v) (i : Var v) : ZMod 3 :=
  if a.wire = i then (if a.negated then -1 else 1) else 0

def Triple.coeff (t : Triple v) (i : Var v) := t.a.coeff i + t.b.coeff i + t.c.coeff i

theorem Lit.dot (a : Lit v) (b : Choice v) :
    ∑ i, a.coeff i * sign (b i) = sign (a.val (b none) (fun j => b (some j))) := by
  simp only [Lit.coeff, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rcases a with ⟨_ | i, s⟩
  · cases s <;> cases b none <;> simp [Lit.val, sign]
  · cases s <;> cases h : b (some i) <;> simp [Lit.val, sign, h]

theorem Triple.dot_iff (t : Triple v) (b : Choice v) :
    (∑ i, t.coeff i * sign (b i)) ≠ 0 ↔
      t.Pass (b none) (fun j => b (some j)) := by
  simp only [Triple.coeff, add_mul, sum_add_distrib, Lit.dot, Triple.Pass, trit_iff]

structure Table (F : List (Triple v)) (D : ℕ) where
  L : Var v → Fin D → Var v → Fin D → ZMod 2
  B : Aux v → Aux v → ZMod 2
  rootBit : Var v → Var v → ZMod 2
  trit : Fin F.length → Var v → Fin D → ZMod 3

namespace Table
variable {F : List (Triple v)} (T : Table F D)

def linear (k : Var v) (j : Fin D) (z : Copies v D) : ZMod 2 :=
  ∑ i, ∑ l, T.L k j i l * bit (z i l)

def matrix (s : Vector v) : Vector v := fun r => ∑ i, T.B r i * s i

def ratio (j : Fin F.length) (z : Copies v D) : ZMod 3 :=
  ∑ i, ∑ l, T.trit j i l * sign (z i l)

/-- Surviving factor at a root. The diagonal is omitted. -/
def root (b : Choice v) (i : Var v) : ZMod 2 :=
  bit (b i) * T.matrix (fun _ => 1) (.inl i) +
    ∑ j ∈ univ.erase i, (bit (b j) + bit (b i)) * T.rootBit i j

def Controls (z : Copies v D) (s : Vector v) : Prop :=
  ∀ k j, T.linear k j z = T.matrix s (.inr k)

def Clauses (z : Copies v D) : Prop := ∀ j, T.ratio j z ≠ 0

variable [NeZero D]

def target (b : Choice v) : Vector v
  | .inl i => T.root b i
  | .inr k => T.linear k 0 (repeatBits b)

def Tests (z : Copies v D) (s : Vector v) : Prop :=
  T.Controls z s ∧ (∀ i, T.matrix s (.inl i) = T.root (first z) i) ∧ T.Clauses z

structure Ranks : Prop where
  span : ∀ i l, ∃ w : Var v → Fin D → ZMod 2, ∀ z : Copies v D,
    bit (z i l) - bit (z i 0) =
      ∑ k, ∑ j, w k j * (T.linear k j z - T.linear k 0 z)
  rotations : ∀ k j i, (∑ l, T.L k j i l) = ∑ l, T.L k 0 i l
  basis : Function.Bijective T.matrix
  program : ∀ j i, (∑ l, T.trit j i l) = (F.get j).coeff i

theorem agreement (r : T.Ranks) {z : Copies v D} {s : Vector v} (h : T.Controls z s) :
    z = repeatBits (first z) := by
  funext i l
  obtain ⟨w, hw⟩ := r.span i l
  apply bit_inj
  apply sub_eq_zero.mp
  change bit (z i l) - bit (z i 0) = 0
  unfold Controls at h
  rw [hw]
  simp [h]

theorem rotate (r : T.Ranks) (b : Choice v) (k : Var v) (j : Fin D) :
    T.linear k j (repeatBits b) = T.linear k 0 (repeatBits b) := by
  simp only [linear, repeatBits, ← sum_mul]
  exact sum_congr rfl fun i _ => by rw [r.rotations k j i]

theorem clauses_iff (r : T.Ranks) (b : Choice v) :
    T.Clauses (repeatBits b) ↔ Holds F (b none) (fun i => b (some i)) := by
  unfold Holds Clauses
  rw [List.forall_mem_iff_get]
  apply forall_congr'
  intro j
  rw [← Triple.dot_iff (F.get j) b]
  simp only [ratio, repeatBits, ← sum_mul, r.program]

theorem tests_iff (r : T.Ranks) (b : Choice v) (s : Vector v) :
    T.Tests (repeatBits b) s ↔
      T.matrix s = T.target b ∧ Holds F (b none) (fun i => b (some i)) := by
  rw [Tests, T.clauses_iff r]
  constructor
  · rintro ⟨hc, hr, h⟩
    refine ⟨?_, h⟩
    funext row
    cases row with
    | inl i => exact hr i
    | inr k => exact (hc k 0).symm
  · rintro ⟨hm, h⟩
    refine ⟨fun k j => ?_, fun i => ?_, h⟩
    · rw [T.rotate r b k j, hm]
      rfl
    · rw [hm]
      rfl

/-- Precisely one setting of the auxiliary bits completes each satisfying
block assignment. Unsatisfying blocks have no completion. -/
theorem completion (r : T.Ranks) (b : Choice v) :
    (∃! s, T.Tests (repeatBits b) s) ↔ Holds F (b none) (fun i => b (some i)) := by
  constructor
  · rintro ⟨s, hs, _⟩
    exact ((T.tests_iff r b s).mp hs).2
  · intro h
    obtain ⟨s, hs, hu⟩ := r.basis.existsUnique (T.target b)
    exact ⟨s, (T.tests_iff r b s).mpr ⟨hs, h⟩,
      fun u he => hu u ((T.tests_iff r b u).mp he).1⟩

end Table
end Andreev
