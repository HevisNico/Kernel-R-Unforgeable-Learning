module

public import AndreevMachineBasic

/-! # Nested loop clocks and saved inputs

The fifth stack holds the remaining iterations of each open loop.
Each saved input is followed by the current unary index on stack D.
All operations preserve the data of enclosing loops.
-/

@[expose] public section
namespace Andreev.Machine
open Program BitProgram

def tickClock := act fun _ => ⟨.pop,.stay,.stay,.stay,.push true⟩
def setClock := ((act fun _ => ⟨.stay,.stay,.stay,.stay,.push false⟩).seq
  (repeatWhile top tickClock)).seq pop
def decClock := act fun _ => ⟨.stay,.stay,.stay,.stay,.pop⟩
def running (v : View) := v.e.getD false

theorem clock_run (n : ℕ) (a d e : Tape) :
    setClock.Runs (frame (number n ++ a) d e) (frame a d (number n ++ e)) (2*n+3) := by
  have move (n k : ℕ) :
      (repeatWhile top tickClock).Runs (frame (number n ++ a) d (number k ++ e))
        (frame (false::a) d (number (n+k) ++ e)) (2*n+1) := by
    induction n generalizing k with
    | zero => rw [Nat.zero_add]; exact stop rfl
    | succ n ih =>
      rw [Nat.succ_add,← Nat.add_succ]
      have h : tickClock.Runs (frame (number (n+1) ++ a) d (number k ++ e))
          (frame (number n ++ a) d (number (k+1) ++ e)) 1 := runAct _ _
      exact (h.more (ih (k+1)) rfl).mono (by omega)
  have init := runAct (fun _ => ⟨.stay,.stay,.stay,.stay,.push false⟩)
    (frame (number n ++ a) d e)
  exact ((init.seq (move n 0)).seq (remove false _ _ _)).mono (by omega)

def insertBit (p : Format) := ((scan true false p).seq (push true)).seq rewind

theorem insert_runs {p : Format} {x : Tape} (h : Fits p x) (a d e : Tape) :
    (insertBit p).Runs (frame (x ++ a) d e) (frame (x ++ true::a) d e) (4*x.length+2) := by
  have mv := scans true false h a [] [] d e
  simp only [addIf,Bool.false_eq_true,↓reduceIte,List.append_nil] at mv
  have pushBit := runAct (fun _ => ⟨.push true,.stay,.stay,.stay,.stay⟩)
    (bank a x.reverse [] d e)
  exact ((mv.seq pushBit).seq (back (true::a) x [] d e)).mono (by omega)

variable {A B C : Type} [Width A] [Width B] [Width C]

theorem save_item (x : A) (a d e : Tape) :
    (save (formatOf A)).Runs (frame (wire x ++ a) d e)
      (frame (wire x ++ a) (wire x ++ d) e) (6*bits x + 2) := by
  simpa only [wire_size] using! save_runs (wire_fits x) a d e

theorem restore_item (x : A) (a d e : Tape) :
    (restore (formatOf A)).Runs (frame a (wire x ++ d) e)
      (frame (wire x ++ a) d e) (4*bits x + 1) := by
  simpa only [wire_size] using! restore_runs (wire_fits x) a d e

theorem bump_index (x : A) (i : ℕ) (a d e : Tape) :
    (exchange (insertBit (formatOf A))).Runs (frame a (wire (x,i) ++ d) e)
      (frame a (wire (x,i+1) ++ d) e) (4*bits x+2) := by
  rw [wire_pair,wire_pair,List.append_assoc,List.append_assoc]
  simpa only [wire_size] using! (insert_runs (wire_fits x) (wire i ++ d) a e).exchange

theorem copy_pair (x : A) (i : ℕ) (y : B) (a d e : Tape) :
    (exchange (save (formatOf (A × ℕ)))).Runs
      (frame (wire y ++ a) (wire (x,i) ++ d) e)
      (frame (wire (x,i,y) ++ a) (wire (x,i) ++ d) e) (6*bits (x,i)+2) := by
  have h := (save_item (x,i) d (wire y ++ a) e).exchange
  simp only [wire_pair,List.append_assoc] at h ⊢
  exact h

theorem Compiled.pair {f : A → B} {g : A → C} {p q : A → ℕ}
    (hf : Compiled f p) (hg : Compiled g q) :
    Compiled (fun x => (f x,g x))
      (fun x => p x + q x + charge (fun y => (f y,g y)) x) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  refine ⟨(((save (formatOf A)).seq G).seq (restore (formatOf A))).seq F,fun x a d e => ?_⟩
  have h := (save_item x a d e).seq (hG x a _ e)
  have k := (h.seq (restore_item x _ d e)).seq (hF x _ d e)
  rw [wire_pair,List.append_assoc]
  exact k.mono (by dsimp only [charge]; omega)

theorem Compiled.seq {f : A → B} {g : B → C} {p : A → ℕ} {q : B → ℕ}
    (hf : Compiled f p) (hg : Compiled g q) :
    Compiled (fun x => g (f x))
      (fun x => p x + q (f x) + charge (fun y => g (f y)) x) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact ⟨F.seq G,fun x a d e => ((hF x a d e).seq (hG (f x) a d e)).mono (by dsimp only; omega)⟩

end Andreev.Machine
