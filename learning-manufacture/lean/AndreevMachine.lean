module

public import AndreevFamilies
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

/-! # A finite-control multi-stack Turing machine

Each of the five binary stacks exposes its top or an empty flag.
One transition can push one bit, pop one bit or leave each stack alone.
None is the stationary halting state. Inputs occupy two stacks, so no
separator is needed. The first stack contains the output at termination.
-/

@[expose] public section
namespace Andreev.Machine

structure Bank (A : Type) where
  a : A
  b : A
  c : A
  d : A
  e : A

abbrev Tape := List Bool
abbrev Store := Bank Tape
abbrev View := Bank (Option Bool)

def start (x w : Tape) : Store := ⟨w,[],[],x,[]⟩

def view (s : Store) : View :=
  ⟨s.a.head?,s.b.head?,s.c.head?,s.d.head?,s.e.head?⟩

inductive Edit
  | stay
  | pop
  | push (b : Bool)

abbrev Ops := Bank Edit

def Edit.apply : Edit → Tape → Tape
  | .stay, l => l
  | .pop, l => l.tail
  | .push b, l => b :: l

def apply (u : Ops) (s : Store) : Store :=
  ⟨u.a.apply s.a,u.b.apply s.b,u.c.apply s.c,u.d.apply s.d,u.e.apply s.e⟩

def idle : Ops := ⟨.stay,.stay,.stay,.stay,.stay⟩

structure Program where
  Q : Type
  [finite : Fintype Q]
  entry : Q
  next : Q → View → Option Q × Ops

attribute [instance] Program.finite

namespace Program

abbrev Config (P : Program) := Option P.Q × Store

def advance (P : Program) (q : P.Q) (s : Store) : P.Config :=
  let u := P.next q (view s)
  (u.1,apply u.2 s)

def tick (P : Program) : P.Config → P.Config
  | (none,s) => (none,s)
  | (some q,s) => P.advance q s

def run (P : Program) (x w : Tape) (t : ℕ) : P.Config :=
  P.tick^[t] (some P.entry,start x w)

theorem run_succ (P : Program) (x w : Tape) (t : ℕ) :
    P.run x w (t+1) = P.tick (P.run x w t) := Function.iterate_succ_apply' _ _ _

inductive Steps (P : Program) : P.Config → P.Config → ℕ → Prop
  | refl (s : P.Config) (n : ℕ) : Steps P s s n
  | step {q : P.Q} {s : Store} {y : P.Config} {n : ℕ} :
      Steps P (P.advance q s) y n → Steps P (some q,s) y (n+1)

def Runs (P : Program) (x y : Store) (n : ℕ) :=
  P.Steps (some P.entry,x) (none,y) n

variable {P R : Program} {s t u : P.Config} {n m : ℕ} {x y z : Store}

theorem Steps.mono (h : P.Steps s t n) (le : n ≤ m) : P.Steps s t m := by
  induction h generalizing m with
  | refl => exact .refl _ _
  | step _ ih =>
    cases m with
    | zero => omega
    | succ k => exact .step (ih (by omega))

theorem Runs.mono (h : P.Runs x y n) (le : n ≤ m) : P.Runs x y m := Steps.mono h le

theorem Steps.trans (h : P.Steps s t n) (g : P.Steps t u m) : P.Steps s u (n+m) := by
  induction h with
  | refl => exact g.mono (by omega)
  | step _ ih =>
    rw [Nat.succ_add]
    exact .step (ih g)

theorem Steps.halted (h : P.Steps s t n) (halt : t.1 = none) : P.tick^[n] s = t := by
  induction h with
  | refl t n =>
    have eq : P.tick t = t := by rcases t with ⟨_|q,t⟩; rfl; cases halt
    exact Function.iterate_fixed eq n
  | step _ ih =>
    rw [Function.iterate_succ_apply]
    exact ih halt

theorem Runs.result (h : P.Runs (start x₁ x₂) y n) (le : n ≤ m) :
    P.run x₁ x₂ m = (none,y) :=
  Steps.halted (h.mono le) rfl

theorem Steps.lift (h : P.Steps s t n) (f : Option P.Q → Option R.Q)
    (sim : ∀ q v, ∃ r, f (some q) = some r ∧
      R.advance r v = (f (P.advance q v).1,(P.advance q v).2)) :
    R.Steps (f s.1,s.2) (f t.1,t.2) n := by
  induction h with
  | refl => exact .refl _ _
  | @step q v _ _ _ ih =>
    obtain ⟨r,e,h⟩ := sim q v
    change R.Steps (f (some q),v) _ _
    rw [e]
    exact .step (h.symm ▸ ih)

end Program
end Andreev.Machine
