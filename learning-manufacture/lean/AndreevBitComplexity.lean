module

public import AndreevBitSites
public import AndreevBitRate

/-! # Exact complexity criterion for both forward functions

The forward functions return p, t and a row-major bit matrix. The
converse needs a cost bound only on encodings of legitimate circuits.
In fact it uses only the length of the first output stack on circuits
with no gates. The forward implication constructs a single bit program
for the whole function, with an explicit charge for each copy.
-/

@[expose] public section
namespace Andreev.BitProgram
open Families

def Timed (f : Gates.Input → Forward.Output) : Prop :=
  ∃ (cost : Gates.Input → ℕ) (q : ℕ → ℕ), Nonempty (Code f cost) ∧ Poly q ∧
    ∀ {n v : ℕ} (g : Circuit n v),
      cost (Gates.encode g) ≤ q v ∧ bits (f (Gates.encode g)) ≤ q v

theorem field_mono (v b : ℕ) : Tower.field v 0 ≤ Tower.field v b := by
  obtain ⟨prime,large,div⟩ := Tower.correct v b
  have e : Nat.clog 3 (max 3 (max (3*v+1) 0)) ≤ Nat.clog 3 (max 3 (max (3*v+1) b)) :=
    Nat.clog_mono_right 3 (by omega)
  have le : Tower.orbit v 0 ≤ Tower.orbit v b := Nat.pow_le_pow_right (by decide) e
  have inc : Tower.orbit v 0 ∣ Tower.orbit v b := pow_dvd_pow _ e
  exact Tower.least ⟨prime, lt_of_le_of_lt (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)) 2) large,
    (Nat.mul_dvd_mul_left 4 inc).trans div⟩

theorem Timed.necessary {f : Gates.Input → Forward.Output} (h : Timed f) (b : ℕ)
    (out : ∀ {n v : ℕ} (g : Circuit n v), (f (Gates.encode g)).1 = Tower.field v b) :
    ∃ c L, Tower.Estimate c L := by
  obtain ⟨_,q,_,poly,le⟩ := h
  apply Fast.necessary
  refine poly.mono ?_
  intro v
  let g : Circuit v v := ⟨.inputs,refLit⟩
  have hi := (le g).2
  rw [pair_bits, out, nat_bits] at hi
  exact (field_mono v b).trans (by omega)

theorem Forward.complexity :
    Timed Forward.reduce ↔ ∃ c L, Tower.Estimate c L := by
  constructor
  · intro h
    apply h.necessary 0
    intro n v g
    simp only [Forward.reduce, Forward.parameter_spec]
  · rintro ⟨_,_,h⟩
    exact Forward.time h Forward.fast_sites

theorem Pad.complexity (a b : ℕ) :
    Timed (Pad.reduce a b) ↔ ∃ c L, Tower.Estimate c L := by
  constructor
  · intro h
    apply h.necessary b
    intro n v g
    simp only [Pad.reduce, Forward.parameter_spec]
  · rintro ⟨_,_,h⟩
    exact Pad.time h Forward.fast_sites a b

theorem both {c L : ℕ} (h : Tower.Estimate c L) :
    Fast Forward.reduce ∧ ∀ a b, Fast (Pad.reduce a b) :=
  ⟨Forward.fast_reduce h Forward.fast_sites, Pad.fast_reduce h Forward.fast_sites⟩

end Andreev.BitProgram
