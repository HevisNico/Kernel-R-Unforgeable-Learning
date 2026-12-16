module

public import AndreevBitTime
public import Mathlib.Data.List.OfFn

/-! # Fixing the external input of a generated circuit

Replace each external input by a constant gate. In reverse order
these gates reproduce precisely the original wire numbering, so
the entire original gate list and the output pointer can be reused.
The free wires are exactly the witness bits.
-/

@[expose] public section
namespace Andreev.BitProgram.Gates
open Clauses

abbrev Message := ℕ × List Bool

def message {e : ℕ} (x : Bits e) : Message := (e,List.ofFn x)

def fixed (b : Bool) : Gate := ((0,b),ref)

def prepend (x : List Bool) (l : List Gate) : ℕ → List Gate
  | 0 => l
  | i+1 => fixed (read x i false) :: prepend x l i

theorem prepend_cons (b : Bool) (xs : List Bool) (l : List Gate) (i : ℕ) :
    prepend (b::xs) l (i+1) = prepend xs (fixed b :: l) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prepend, ih]
    rfl

theorem prepend_size (xs : List Bool) (l : List Gate) (i : ℕ) :
    bits (prepend xs l i) = 5*i + bits l := by
  induction i with
  | zero => simp [prepend]
  | succ i ih =>
    rw [prepend,cons_bits,ih]
    simp only [fixed,ref,pair_bits,nat_bits,bool_bits]
    omega

open Fast in
theorem fast_prepend :
    Fast (fun x : Message × List Gate => prepend x.1.2 x.2 x.1.1) := by
  let body : (Message × List Gate) × ℕ × List Gate → List Gate := fun z =>
    fixed (read z.1.1.2 z.2.1 false) :: z.2.2
  have work : Fast body := by
    have b : Fast (fun z : (Message × List Gate) × ℕ × List Gate =>
        read z.1.1.2 z.2.1 false) :=
      (snd.comp (fst.comp fst)).get (fst.comp snd) (constBool false)
    exact push.comp (((zero.pair b).pair fast_ref).pair (snd.comp snd))
  refine iterate (fst.comp fst) snd work (fun x => prepend x.1.2 x.2) (fun _ => rfl)
    (fun _ _ _ => rfl) (Families.Poly.linear.scale 6) ?_
  intro x m h i hi
  rw [prepend_size]
  simp only [pair_bits,nat_bits] at h
  omega

def specialize (x : Message) (g : Input) : Input :=
  ((g.1.1 - x.1,g.1.2.1 + x.1,prepend x.2 g.1.2.2 x.1),g.2)

open Fast in
theorem fast_specialize : Fast (fun z : Message × Input => specialize z.1 z.2) := by
  have e : Fast (fun z : Message × Input => z.1.1) := fst.comp fst
  have g : Fast (fun z : Message × Input => z.2.1) := fst.comp snd
  exact (((fst.comp g).sub e).pair (((fst.comp (snd.comp g)).add e).pair
    (fast_prepend.comp (fst.pair (snd.comp (snd.comp g)))))).pair (snd.comp snd)

variable {e n v : ℕ}

theorem init (x : Bits e) (n : ℕ) :
    ∃ c : Net n (e+n), (∀ w, List.ofFn (c.run w) = List.ofFn x ++ List.ofFn w) ∧
      ∀ l, gates c ++ l = prepend (List.ofFn x) l e := by
  induction e with
  | zero =>
    rw [Nat.zero_add]
    refine ⟨.inputs,fun w => ?_,fun l => ?_⟩
    · simp [Net.run]
    · rfl
  | succ e ih =>
    obtain ⟨prev,run,eq⟩ := ih (fun i => x i.succ)
    rw [Nat.succ_add]
    refine ⟨.gate prev ⟨none,x 0⟩ refLit,fun w => ?_,fun l => ?_⟩
    · rw [Net.run,List.ofFn_succ,List.ofFn_succ (f := x)]
      simp only [Fin.cons_zero, Fin.cons_succ, run, List.cons_append]
      cases x 0 <;> simp [Lit.val,refLit]
    · rw [gates,List.append_assoc,List.ofFn_succ (f := x),prepend_cons]
      exact eq _

theorem apply_net (x : Bits e) (g : Net (e+n) v) :
    ∃ c : Net n v, (∀ w, c.run w = g.run (Fin.append x w)) ∧
      ∀ l, gates c ++ l = prepend (List.ofFn x) (gates g ++ l) e := by
  induction g with
  | inputs =>
    obtain ⟨c,h,eq⟩ := init x n
    refine ⟨c,fun w => List.ofFn_injective ?_,eq⟩
    rw [h,Net.run,List.ofFn_fin_append]
  | gate g a b ih =>
    obtain ⟨c,h,eq⟩ := ih
    refine ⟨.gate c a b,fun w => ?_,fun l => ?_⟩
    · rw [Net.run,Net.run,h]
    · rw [gates,gates,List.append_assoc,List.append_assoc]
      exact eq _

theorem specialize_spec (x : Bits e) (g : Circuit (e+n) v) :
    ∃ c : Circuit n v, specialize (message x) (encode g) = encode c ∧
      ∀ w, c.Accept w ↔ g.Accept (Fin.append x w) := by
  obtain ⟨c,h,eq⟩ := apply_net x g.net
  refine ⟨⟨c,g.out⟩,?_,fun w => ?_⟩
  · have list := eq []
    rw [List.append_nil,List.append_nil] at list
    have := size g.net
    simp only [specialize,message,encode,← list]
    congr 3 <;> omega
  · simp only [Circuit.Accept,h]

end Andreev.BitProgram.Gates
