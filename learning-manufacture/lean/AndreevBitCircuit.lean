module

public import AndreevBitClauses

/-! # A uniform compiler from circuits to signed triples

A gate contains two signed pointers into the existing wires. Its output
number is inferred from its position. The input count, gate count and
pointers are stacks. The size estimate includes all intermediate triples.
-/

@[expose] public section
namespace Andreev.BitProgram
open Families

theorem read_bits {A : Type} [Width A] (l : List A) (i : ℕ) (d : A) :
    bits (read l i d) ≤ bits l + bits d := by
  induction l generalizing i with
  | nil => simp [read]
  | cons a l ih =>
    rw [cons_bits]
    cases i with
    | zero => change bits a ≤ _; omega
    | succ i =>
      change bits (read l i d) ≤ _
      have := ih i
      omega

namespace Gates
open Clauses

abbrev Gate := Literal × Literal
abbrev Data := ℕ × ℕ × List Gate
abbrev Input := Data × Literal

def flip (a : Literal) : Literal := (a.1, !a.2)

def emit (g : Gate) (k : ℕ) (l : List Row) : List Row :=
  (g.1,g.2,(k,true)) :: (flip g.1,(k,false),ref) :: (flip g.2,(k,false),ref) :: l

def collect (z : Data) : ℕ → List Row
  | 0 => []
  | i+1 => emit (read z.2.2 i (ref,ref)) (z.1+i+1) (collect z i)

def compile (z : Input) : List Row := (ref,ref,z.2) :: collect z.1 z.1.2.1

theorem storage (z : Data) (m : ℕ) (h : bits z ≤ m) (i : ℕ) (hi : i ≤ z.2.1) :
    bits (collect z i) ≤ (8*m+30)*i + 1 := by
  induction i with
  | zero => simp [collect]
  | succ i ih =>
    have prev := ih (by omega)
    have size := read_bits z.2.2 i (ref,ref)
    rw [collect, Nat.mul_succ]
    simp only [emit, flip, ref, cons_bits, pair_bits, bool_bits, nat_bits] at size h ⊢
    omega

open Fast in
theorem fast_emit : Fast (fun x : Gate × ℕ × List Row => emit x.1 x.2.1 x.2.2) := by
  have a : Fast (fun x : Gate × ℕ × List Row => x.1.1) := fst.comp fst
  have b : Fast (fun x : Gate × ℕ × List Row => x.1.2) := snd.comp fst
  have k : Fast (fun x : Gate × ℕ × List Row => x.2.1) := fst.comp snd
  have neg : Fast flip := fst.pair snd.neg
  have tail := (k.pair (constBool false)).pair fast_ref
  have last := push.comp (((neg.comp b).pair tail).pair (snd.comp snd))
  have rest := push.comp (((neg.comp a).pair tail).pair last)
  exact push.comp ((a.pair (b.pair (k.pair (constBool true)))).pair rest)

open Fast in
theorem fast_collect : Fast (fun z : Data => collect z z.2.1) := by
  let body : Data × ℕ × List Row → List Row := fun z =>
    emit (read z.1.2.2 z.2.1 (ref,ref)) (z.1.1+z.2.1+1) z.2.2
  have work : Fast body := by
    have i : Fast (fun z : Data × ℕ × List Row => z.2.1) := fst.comp snd
    have g := (snd.comp (snd.comp fst)).get i (fast_ref.pair fast_ref)
    exact fast_emit.comp (g.pair ((inc.comp ((fst.comp fst).add i)).pair (snd.comp snd)))
  refine iterate (fst.comp snd) nil work collect (fun _ => rfl) (fun _ _ _ => rfl)
    ((poly_mul ((Poly.linear.scale 8).add (.const 30)) Poly.linear).add (.const 1)) ?_
  intro z m h i hi
  apply (storage z m h i hi).trans
  simp only [pair_bits, nat_bits] at h
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1

open Fast in
theorem fast : Fast compile :=
  push.comp ((fast_ref.pair (fast_ref.pair snd)).pair (fast_collect.comp fst))

variable {n v : ℕ}

def gates : {v : ℕ} → Net n v → List Gate
  | _, .inputs => []
  | _, .gate c a b => gates c ++ [(literal a, literal b)]

def encode (c : Circuit n v) : Input :=
  ((n,v-n,gates c.net), literal c.out)

theorem size (c : Net n v) : n + (gates c).length = v := by
  induction c with
  | inputs => simp [gates]
  | gate c a b ih => simp only [gates, List.length_append, List.length_singleton]; omega

theorem stable (n k : ℕ) (l : List Gate) (g : Gate) (i : ℕ) (hi : i ≤ l.length) :
    collect (n,k,l++[g]) i = collect (n,l.length,l) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [collect, collect, ih (by omega)]
    simp only [read, List.getElem?_append_left (show i < l.length from hi)]

theorem shift (a : Lit v) : literal a.shift = literal a := by
  rcases a with ⟨_|i,s⟩ <;> simp [Lit.shift, literal, index]

theorem rows (c : Net n v) :
    collect (n,(gates c).length,gates c) (gates c).length = c.triples.map row := by
  induction c with
  | inputs => rfl
  | @gate v c a b ih =>
    have rest : (c.triples.map Triple.shift).map row = c.triples.map row := by
      rw [List.map_map]
      apply List.map_congr_left
      intro t _
      simp [Function.comp, row, Triple.shift, shift]
    simp only [gates, List.length_append, List.length_singleton, Net.triples, List.map_cons, rest]
    rw [collect, stable _ _ _ _ _ le_rfl, ih, size c]
    have neg (w : Lit (v+1)) : literal w.flip = flip (literal w) := rfl
    simp only [read, List.getElem?_concat_length, Option.getD_some, emit, row, neg, shift]
    rfl

theorem spec (c : Circuit n v) : compile (encode c) = c.formula.map row := by
  have count : v-n = (gates c.net).length := by have := size c.net; omega
  simp only [compile, encode, count, rows, Circuit.formula, List.map_cons]
  rfl

end Gates
end Andreev.BitProgram
