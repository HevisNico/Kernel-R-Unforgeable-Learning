module

public import AndreevMachineClasses

/-! # The finite local rule for one space-time cell

Every depth stores the control state and one symbol (or blank) per
stack. The next cell uses the five stack tops and the two neighbors.
-/

@[expose] public section
namespace Andreev.Machine.Grid
open Program

instance {A : Type} [Fintype A] : Fintype (Bank A) :=
  Fintype.ofEquiv (A × A × A × A × A)
    ⟨fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩,
      fun s => (s.a,s.b,s.c,s.d,s.e),fun _ => rfl,fun _ => rfl⟩

abbrev Cell (P : Program) := Option P.Q × View

def blank : View := ⟨none,none,none,none,none⟩

def row (s : Store) (i : ℕ) : View := ⟨s.a[i]?,s.b[i]?,s.c[i]?,s.d[i]?,s.e[i]?⟩

def cell (P : Program) (y : P.Config) (i : ℕ) : Cell P := (y.1,row y.2 i)

theorem top (s : Store) : row s 0 = view s := by
  have e (l : Tape) : l[0]? = l.head? := by cases l <;> rfl
  simp [row,view,e]

def changeAt (e : Edit) (zero : Bool) (l a r : Option Bool) : Option Bool :=
  match e with
  | .stay => a
  | .pop => r
  | .push b => if zero then some b else l

theorem changeAt_eq (e : Edit) (s : Tape) (i : ℕ) :
    changeAt e (decide (i = 0)) s[i-1]? s[i]? s[i+1]? = (e.apply s)[i]? := by
  cases e with
  | stay => rfl
  | pop => exact (List.getElem?_tail).symm
  | push b => cases i <;> rfl

def changeAll (op : Ops) (z : Bool) (l a r : View) : View :=
  ⟨changeAt op.a z l.a a.a r.a, changeAt op.b z l.b a.b r.b, changeAt op.c z l.c a.c r.c,
    changeAt op.d z l.d a.d r.d, changeAt op.e z l.e a.e r.e⟩

theorem changeAll_eq (op : Ops) (s : Store) (i : ℕ) :
    changeAll op (decide (i = 0)) (row s (i-1)) (row s i) (row s (i+1)) =
      row (Machine.apply op s) i := by
  simp only [changeAll,row,Machine.apply,changeAt_eq]

def step (P : Program) (z : Bool) (h : Cell P) (l a r : View) : Cell P :=
  match h.1 with
  | none => (none,a)
  | some q =>
    let u := P.next q h.2
    (u.1,changeAll u.2 z l a r)

theorem step_eq (P : Program) (y : P.Config) (i : ℕ) :
    step P (decide (i = 0)) (cell P y 0) (row y.2 (i-1)) (row y.2 i) (row y.2 (i+1)) =
      cell P (P.tick y) i := by
  rcases y with ⟨_|q,s⟩
  · rfl
  · simp only [cell,step,top,tick,advance,changeAll_eq]

def Small (k : ℕ) (s : Store) :=
  s.a.length ≤ k ∧ s.b.length ≤ k ∧ s.c.length ≤ k ∧ s.d.length ≤ k ∧ s.e.length ≤ k

theorem grow (e : Edit) (s : Tape) : (e.apply s).length ≤ s.length+1 := by
  cases e <;> simp [Edit.apply]
  omega

theorem grow_store {k : ℕ} {s : Store} (op : Ops) (h : Small k s) :
    Small (k+1) (Machine.apply op s) := by
  have b (e : Edit) (l : Tape) (hl : l.length ≤ k) := (grow e l).trans (Nat.succ_le_succ hl)
  exact ⟨b _ _ h.1,b _ _ h.2.1,b _ _ h.2.2.1,b _ _ h.2.2.2.1,b _ _ h.2.2.2.2⟩

theorem grow_tick (P : Program) (y : P.Config) {k : ℕ} (h : Small k y.2) :
    Small (k+1) (P.tick y).2 := by
  rcases y with ⟨_|q,s⟩
  · exact grow_store idle h
  · exact grow_store (P.next q (view s)).2 h

def depth (V : Checker) (n : ℕ) := n + V.limit.atSize n + V.time.atSize n + 1

theorem outside (V : Checker) (x w : Tape) (hw : w.length ≤ V.limit.atSize x.length)
    {t i : ℕ} (ht : t ≤ V.time.atSize x.length) (hi : depth V x.length ≤ i) :
    row (V.machine.run x w t).2 i = blank := by
  have sz (j : ℕ) : Small (x.length + V.limit.atSize x.length + j) (V.machine.run x w j).2 := by
    induction j with
    | zero =>
      change Small _ (start x w)
      simp [start,Small,hw.trans (Nat.le_add_left _ _)]
    | succ j ih => rw [run_succ]; exact grow_tick _ _ ih
  have h := sz t
  unfold depth at hi
  unfold Small at h
  unfold row blank
  congr 1 <;> apply List.getElem?_eq_none <;> omega

end Andreev.Machine.Grid
