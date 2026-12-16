module

public import AndreevMachineScan

/-! # Copy and restore for subroutine calls

A and D carry the active register and saved values. B and C are
empty between calls. E is reserved for loop clocks. Swapping the
two pairs of stacks allows the same subroutines in either direction.
-/

@[expose] public section
namespace Andreev.Machine
open Program BitProgram

def flip {A : Type} (s : Bank A) : Bank A := ⟨s.d,s.c,s.b,s.a,s.e⟩

def exchange (P : Program) : Program where
  Q := P.Q
  entry := P.entry
  next q v := let u := P.next q (flip v); (u.1,flip u.2)

variable {P : Program} {n : ℕ} {s t : P.Config}

theorem flip_steps (h : P.Steps s t n) :
    (exchange P).Steps (s.1,flip s.2) (t.1,flip t.2) n := by
  induction h with
  | refl => exact .refl _ _
  | step _ ih => exact .step ih

theorem Program.Runs.exchange {x y : Store} (h : P.Runs x y n) :
    (Machine.exchange P).Runs (flip x) (flip y) n := flip_steps h

def rewind := repeatWhile (fun v => v.b.isSome)
  (act fun v => ⟨.push (v.b.getD false),.pop,.stay,.stay,.stay⟩)

theorem rewind_all (a b c d e : Tape) :
    rewind.Runs (bank a b c d e) (bank (b.reverse ++ a) [] c d e) (2*b.length+1) := by
  induction b generalizing a with
  | nil => exact stop rfl
  | cons t b ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    unfold rewind at ih ⊢
    have step := runAct (fun v => ⟨.push (v.b.getD false),.pop,.stay,.stay,.stay⟩)
      (bank a (t::b) c d e)
    exact (step.more (ih (t::a)) rfl).mono (by omega)

theorem back (a x c d e : Tape) :
    rewind.Runs (bank a x.reverse c d e) (bank (x ++ a) [] c d e) (2*x.length+1) := by
  simpa only [List.reverse_reverse,List.length_reverse] using rewind_all a x.reverse c d e

def save (p : Format) := ((scan true true p).seq rewind).seq (exchange rewind)
def restore (p : Format) := (exchange (scan false true p)).seq rewind
def drop (p : Format) := scan false false p
def first (p q : Format) := ((scan true false p).seq (drop q)).seq rewind

variable {p q : Format} {x y : Tape}

theorem save_runs (h : Fits p x) (a d e : Tape) :
    (save p).Runs (bank (x ++ a) [] [] d e) (bank (x ++ a) [] [] (x ++ d) e)
      (6*x.length + 2) := by
  have move := scans true true h a [] [] d e
  simp only [addIf,↓reduceIte,List.append_nil] at move
  have rev := back a x x.reverse d e
  have other := (back d x [] (x ++ a) e).exchange
  exact ((move.seq rev).seq other).mono (by omega)

theorem restore_runs (h : Fits p x) (a d e : Tape) :
    (restore p).Runs (bank a [] [] (x ++ d) e) (bank (x ++ a) [] [] d e)
      (4*x.length + 1) := by
  have move := scans false true h d [] [] a e
  simp only [addIf,Bool.false_eq_true,↓reduceIte,List.append_nil] at move
  exact (move.exchange.seq (back a x [] d e)).mono (by omega)

theorem drop_runs (h : Fits p x) (a b c d e : Tape) :
    (drop p).Runs (bank (x ++ a) b c d e) (bank a b c d e) (2*x.length) :=
  scans false false h a b c d e

theorem first_runs (h : Fits p x) (g : Fits q y) (a d e : Tape) :
    (first p q).Runs (bank (x ++ y ++ a) [] [] d e) (bank (x ++ a) [] [] d e)
      (4*x.length + 2*y.length + 1) := by
  have mv := scans true false h (y ++ a) [] [] d e
  simp only [addIf,Bool.false_eq_true,↓reduceIte,List.append_nil] at mv
  rw [List.append_assoc]
  exact ((mv.seq (drop_runs g a x.reverse [] d e)).seq (back a x [] d e)).mono (by omega)

end Andreev.Machine
