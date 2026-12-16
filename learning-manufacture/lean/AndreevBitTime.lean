module

public import AndreevBitMap

/-! # Time measured in the number of circuit wires -/

@[expose] public section
namespace Andreev.BitProgram
open Families

namespace Gates
variable {n v : ℕ}

theorem append_bits {A : Type} [Width A] (l : List A) (a : A) :
    bits (l ++ [a]) = bits l + 1 + bits a := by
  induction l with
  | nil => simp; omega
  | cons x l ih => simp only [List.cons_append, cons_bits, ih]; omega

theorem literal_size (a : Lit v) : bits (Clauses.literal a) ≤ v+2 := by
  have := Clauses.bound a.wire
  simp only [Clauses.literal, pair_bits, bool_bits, nat_bits]
  omega

theorem gates_size (c : Net n v) : bits (gates c) ≤ 3*(v+1)^2 := by
  induction c with
  | inputs => simp [gates]; nlinarith [Nat.zero_le n]
  | gate c a b ih =>
    rw [gates, append_bits, pair_bits]
    nlinarith [literal_size a, literal_size b]

theorem size_bound (g : Circuit n v) : bits (encode g) ≤ 8*(v+1)^2 := by
  have := size g.net
  have e : n+1 + (v-n+1) = v+2 := by omega
  simp only [encode, pair_bits, nat_bits]
  have h := literal_size g.out
  rw [pair_bits, nat_bits] at h
  nlinarith [gates_size g.net, Nat.zero_le v]

end Gates
namespace Forward

theorem time {c L : ℕ} (estimate : Tower.Estimate c L) (cost : Fast sites) :
    ∃ (t : Gates.Input → ℕ) (q : ℕ → ℕ), Nonempty (Code reduce t) ∧ Poly q ∧
      ∀ {n v : ℕ} (g : Circuit n v),
        t (Gates.encode g) ≤ q v ∧ bits (reduce (Gates.encode g)) ≤ q v := by
  obtain ⟨t, q, code, poly, le⟩ := fast_reduce estimate cost
  exact ⟨t, _, code, poly_comp poly (((Poly.linear.add (.const 1)).pow 2).scale 8),
    fun g => le _ _ (Gates.size_bound g)⟩

/-- On input-only circuits even the first output stack forces a
polynomial least-prime estimate along the tower. -/
theorem necessary (h : Fast reduce) : ∃ c L, Tower.Estimate c L := by
  obtain ⟨_, q, _, poly, bound⟩ := Fast.fst.comp h
  apply Fast.necessary
  refine (poly_comp poly (((Poly.linear.add (.const 1)).pow 2).scale 8)).mono ?_
  intro v
  let c : Circuit v v := ⟨.inputs,refLit⟩
  have le := (bound _ _ (Gates.size_bound c)).2
  simp only [reduce, parameter_spec, nat_bits] at le
  exact (Nat.le_succ _).trans le

theorem fast_iff (cost : Fast sites) : Fast reduce ↔ ∃ c L, Tower.Estimate c L :=
  ⟨necessary, fun ⟨_,_,h⟩ => fast_reduce h cost⟩

end Forward
end Andreev.BitProgram
