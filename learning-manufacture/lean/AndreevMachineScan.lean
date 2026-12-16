module

public import AndreevWire
public import AndreevMachineControl

/-! # Scanning one register without touching its suffix

The two switches select which scratch stacks receive the contents
in reverse order. A well-formed register takes two transitions per
bit or fewer, independently of nesting depth.
-/

@[expose] public section
namespace Andreev.Machine
open Program BitProgram

abbrev bank (a b c d e : Tape) : Store := ⟨a,b,c,d,e⟩

def top (v : View) := v.a.getD false
def writeIf (f b : Bool) : Edit := if f then .push b else .stay

def move (l r : Bool) : Program :=
  act fun v => ⟨.pop,writeIf l (top v),writeIf r (top v),.stay,.stay⟩

def addIf (l : Bool) (x b : Tape) := if l then x.reverse ++ b else b

def scan (l r : Bool) : Format → Program
  | .bit => move l r
  | .unary => (repeatWhile top (move l r)).seq (move l r)
  | .pair p q => (scan l r p).seq (scan l r q)
  | .many p => (repeatWhile top ((move l r).seq (scan l r p))).seq (move l r)

variable {a b c d e x y : Tape} {l r : Bool} {p : Format}

theorem move_bit (l r t : Bool) (a b c d e : Tape) :
    (move l r).Runs (bank (t::a) b c d e)
      (bank a (addIf l [t] b) (addIf r [t] c) d e) 1 := by
  cases l <;> cases r <;> exact runAct _ _

theorem add_append (l : Bool) (x y b : Tape) :
    addIf l (x ++ y) b = addIf l y (addIf l x b) := by
  cases l <;> simp [addIf,List.append_assoc]

theorem add_cons (l t : Bool) (x b : Tape) :
    addIf l (t::x) b = addIf l x (addIf l [t] b) := add_append l [t] x b

def Scans (P : Program) (l r : Bool) (x : Tape) : Prop :=
  ∀ a b c d e, P.Runs (bank (x ++ a) b c d e)
    (bank a (addIf l x b) (addIf r x c) d e) (2*x.length)

theorem Scans.pair {P R : Program} (h : Scans P l r x) (g : Scans R l r y) :
    Scans (P.seq R) l r (x ++ y) := by
  intro a b c d e
  rw [List.append_assoc,add_append,add_append,List.length_append,Nat.mul_add]
  exact (h _ _ _ _ _).seq (g _ _ _ _ _)

theorem scans_number (l r : Bool) (n : ℕ) : Scans (scan l r .unary) l r (number n) := by
  have aux (n : ℕ) (a b c d e : Tape) :
      ∃ s, (repeatWhile top (move l r)).Runs (bank (number n ++ a) b c d e) s (2*n+1) ∧
        (move l r).Runs s (bank a (addIf l (number n) b) (addIf r (number n) c) d e) 1 := by
    induction n generalizing b c with
    | zero => exact ⟨_,stop rfl,move_bit _ _ _ _ _ _ _ _⟩
    | succ n ih =>
      obtain ⟨s,h,g⟩ := ih (addIf l [true] b) (addIf r [true] c)
      rw [number,List.cons_append,add_cons l true (number n),add_cons r true (number n)]
      refine ⟨s,?_,g⟩
      exact ((move_bit l r true _ _ _ _ _).more h rfl).mono (by omega)
  intro a b c d e
  obtain ⟨s,h,g⟩ := aux n a b c d e
  exact (h.seq g).mono (by rw [number_length]; omega)

theorem scans (l r : Bool) (h : Fits p x) : Scans (scan l r p) l r x := by
  induction h with
  | bit t =>
    intro a b c d e
    exact (move_bit l r t a b c d e).mono (by simp)
  | unary n => exact scans_number l r n
  | pair _ _ h g => exact h.pair g
  | @nil p =>
    intro a b c d e
    exact (stop (b := top) (s := bank (false::a) b c d e) rfl).seq
      (move_bit l r false a b c d e)
  | @cons p x y hx hy h g =>
    intro a b c d e
    rw [scan,List.cons_append,List.append_assoc,add_cons l true (x ++ y),
      add_cons r true (x ++ y),add_append l,add_append r,
      List.length_cons,List.length_append]
    have first := (move_bit l r true (x ++ y ++ a) b c d e)
    rw [List.append_assoc] at first
    have aux := first.seq (h (y ++ a) _ _ _ _)
    have rest := g a (addIf l x (addIf l [true] b)) (addIf r x (addIf r [true] c)) d e
    rw [scan] at rest
    exact (Runs.seqMore aux rest rfl).mono (by omega)

end Andreev.Machine
