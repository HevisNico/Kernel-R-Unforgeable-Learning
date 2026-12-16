module

public import AndreevBitProgram
public import AndreevMachineCopy

/-! # Machine implementation of register operations

All routines preserve arbitrary suffixes on the active stack, saved
registers and clocks. This permits nesting subroutines of unbounded
data size with the same five stacks.
-/

@[expose] public section
namespace Andreev.Machine
open Program BitProgram

def frame (x d e : Tape) := bank x [] [] d e
def push (b : Bool) := act fun _ => ⟨.push b,.stay,.stay,.stay,.stay⟩
def pop := act fun _ => ⟨.pop,.stay,.stay,.stay,.stay⟩
def skip := act fun _ => idle

theorem emit (b : Bool) (x d e : Tape) :
    (push b).Runs (frame x d e) (frame (b::x) d e) 1 := runAct _ _

theorem remove (b : Bool) (x d e : Tape) :
    pop.Runs (frame (b::x) d e) (frame x d e) 1 := runAct _ _

theorem stay (s : Store) : skip.Runs s s 1 := runAct _ _

variable {A B C : Type} [Width A] [Width B] [Width C]

def Executes (P : Program) (f : A → B) (t : A → ℕ) : Prop :=
  ∀ (x : A) (a d e : Tape),
    P.Runs (frame (wire x ++ a) d e) (frame (wire (f x) ++ a) d e) (64 * t x)

def Compiled (f : A → B) (t : A → ℕ) : Prop := ∃ P : Program, Executes P f t

theorem discard (x : A) (a d e : Tape) :
    (drop (formatOf A)).Runs (frame (wire x ++ a) d e) (frame a d e) (2*bits x) := by
  simpa only [wire_size] using! drop_runs (wire_fits x) a [] [] d e

theorem keepFirst (x : A) (y : B) (a d e : Tape) :
    (first (formatOf A) (formatOf B)).Runs (frame (wire (x,y) ++ a) d e)
      (frame (wire x ++ a) d e) (4*bits x + 2*bits y + 1) := by
  simpa only [wire_size] using! first_runs (wire_fits x) (wire_fits y) a d e

theorem keepLast (x : A) (y : B) (a d e : Tape) :
    (drop (formatOf A)).Runs (frame (wire (x,y) ++ a) d e)
      (frame (wire y ++ a) d e) (2*bits x) := by
  rw [wire_pair,List.append_assoc]
  exact discard _ _ _ _

theorem constant (y : B) (b : Bool) (hy : wire y = [b]) :
    Compiled (fun _ : A => y) (charge (fun _ => y)) := by
  refine ⟨(drop (formatOf A)).seq (push b),fun x a d e => ?_⟩
  rw [hy]
  exact ((discard x a d e).seq (emit b _ _ _)).mono (by unfold charge; omega)

theorem identity : Compiled (id : A → A) (charge id) :=
  ⟨skip,fun _ _ _ _ => (stay _).mono (by unfold charge; omega)⟩

theorem projectLeft : Compiled (Prod.fst : A × B → A) (charge Prod.fst) := by
  refine ⟨first (formatOf A) (formatOf B),?_⟩
  rintro ⟨x,y⟩ a d e
  exact (keepFirst x y a d e).mono (by simp only [charge,pair_bits]; omega)

theorem projectRight : Compiled (Prod.snd : A × B → B) (charge Prod.snd) := by
  refine ⟨drop (formatOf A),?_⟩
  rintro ⟨x,y⟩ a d e
  exact (keepLast x y a d e).mono (by simp only [charge,pair_bits]; omega)

theorem increment : Compiled Nat.succ (charge Nat.succ) :=
  ⟨push true,fun n a d e => (emit true (wire n ++ a) d e).mono (by unfold charge; omega)⟩

theorem decrement : Compiled Nat.pred (charge Nat.pred) := by
  refine ⟨test top pop skip,fun n a d e => ?_⟩
  cases n with
  | zero => exact ((stay (frame (false::a) d e)).no rfl).mono (by unfold charge; omega)
  | succ n => exact ((remove true (wire n ++ a) d e).yes rfl).mono (by unfold charge; omega)

theorem prependItem : Compiled (fun z : A × List A => z.1 :: z.2)
    (charge (fun z => z.1 :: z.2)) := by
  refine ⟨push true,?_⟩
  rintro ⟨x,l⟩ a d e
  exact (emit true (wire (x,l) ++ a) d e).mono (by unfold charge; omega)

theorem branching :
    Compiled (fun z : Bool × A × A => if z.1 then z.2.1 else z.2.2)
      (charge (fun z => if z.1 then z.2.1 else z.2.2)) := by
  refine ⟨test top (pop.seq (first (formatOf A) (formatOf A))) (pop.seq (drop (formatOf A))),?_⟩
  rintro ⟨b,x,y⟩ a d e
  cases b
  · exact (((remove false _ d e).seq (keepLast x y a d e)).no rfl).mono
      (by simp only [charge,pair_bits]; omega)
  · exact (((remove true _ d e).seq (keepFirst x y a d e)).yes rfl).mono
      (by simp only [charge,pair_bits]; omega)

theorem tailList : Compiled (List.tail : List A → List A) (charge List.tail) := by
  refine ⟨test top (pop.seq (drop (formatOf A))) skip,fun l a d e => ?_⟩
  cases l with
  | nil => exact ((stay (frame (false::a) d e)).no rfl).mono (by unfold charge; omega)
  | cons x l =>
    rw [wire_cons,List.cons_append,List.append_assoc]
    exact (((remove true _ d e).seq (discard x (wire l ++ a) d e)).yes rfl).mono
      (by simp only [charge,cons_bits]; omega)

theorem peekList : Compiled (fun z : List A × A => z.1.headD z.2)
    (charge (fun z => z.1.headD z.2)) := by
  refine ⟨test top (pop.seq (first (formatOf A) (formatOf (List A × A)))) pop,?_⟩
  rintro ⟨l,y⟩ a d e
  cases l with
  | nil => exact ((remove false (wire y ++ a) d e).no rfl).mono (by unfold charge; omega)
  | cons x l =>
    rw [wire_pair,wire_cons,List.cons_append,List.cons_append,List.append_assoc (wire x)]
    exact (((remove true _ d e).seq (keepFirst x (l,y) a d e)).yes rfl).mono
      (by simp only [charge,pair_bits,cons_bits]; omega)

theorem checkTop (f : A → Bool) (h : ∀ x a d e,
    top (view (frame (wire x ++ a) d e)) = !(f x)) : Compiled f (charge f) := by
  let k := drop (formatOf A)
  refine ⟨test top (k.seq (push false)) (k.seq (push true)),fun x a d e => ?_⟩
  have eq := h x a d e
  rw [wire_bool]
  cases b : f x <;> rw [b] at eq
  · exact (((discard x a d e).seq (emit false _ _ _)).yes eq).mono (by unfold charge; omega)
  · exact (((discard x a d e).seq (emit true _ _ _)).no eq).mono (by unfold charge; omega)

end Andreev.Machine
