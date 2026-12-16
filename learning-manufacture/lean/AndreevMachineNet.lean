module

public import AndreevMachineClasses

/-! # Extending a circuit while retaining signed pointers

The builder keeps gates in reverse order. Adding one gate therefore
requires a single list constructor. Input pointers are stable under
all extensions, including pointers used by the running conjunction.
-/

@[expose] public section
namespace Andreev.Machine.Builder
open BitProgram BitProgram.Gates BitProgram.Clauses

abbrev Data := ℕ × List Gate
abbrev Acc := Data × Literal

structure Stage (n : ℕ) where
  v : ℕ
  net : Net n v

variable {n : ℕ}

def init (n : ℕ) : Stage n := ⟨n,.inputs⟩

def Stage.data (s : Stage n) : Data := (s.v,(gates s.net).reverse)

def Stage.Has (s : Stage n) (p : Literal) (L : Bits n → Prop) : Prop :=
  ∃ l : Lit s.v, literal l = p ∧ ∀ x, l.val false (s.net.run x) = true ↔ L x

def Ext (s t : Stage n) : Prop := ∀ p L, s.Has p L → t.Has p L

variable {s t u : Stage n} {p q : Literal} {L K : Bits n → Prop}

theorem Ext.refl (s : Stage n) : Ext s s := fun _ _ h => h
theorem Ext.trans (h : Ext s t) (k : Ext t u) : Ext s u := fun p L => (k p L) ∘ (h p L)

theorem base (s : Stage n) : Ext (init n) s := by
  rcases s with ⟨v,c⟩
  induction c with
  | inputs => exact Ext.refl _
  | gate c a b ih =>
    intro p L h
    obtain ⟨l,rfl,e⟩ := ih p L h
    refine ⟨l.shift,shift _,fun x => ?_⟩
    rw [Lit.val_shift]
    exact e x

theorem flag (s : Stage n) (b : Bool) : s.Has (0,b) (fun _ => b = true) := by
  refine ⟨⟨none,b⟩,rfl,fun x => ?_⟩
  cases b <;> simp [Lit.val]

theorem input (s : Stage n) (i : Fin n) : s.Has (n-i.val,false) (fun x => x i = true) :=
  base s _ _ ⟨⟨some i,false⟩,rfl,fun _ => Iff.rfl⟩

theorem Stage.Has.neg (h : s.Has p L) : s.Has (Gates.flip p) (fun x => ¬L x) := by
  obtain ⟨l,rfl,e⟩ := h
  refine ⟨l.flip,rfl,fun x => ?_⟩
  simp [← e]

def join (d : Data) (p q : Literal) : Acc :=
  ((d.1+1,(p,q)::d.2),(d.1+1,false))

theorem disj (hp : s.Has p L) (hq : s.Has q K) :
    ∃ t : Stage n, ∃ r : Literal, join s.data p q = (t.data,r) ∧ t.v = s.v+1 ∧
      Ext s t ∧ t.Has r (fun x => L x ∨ K x) := by
  obtain ⟨a,rfl,e⟩ := hp
  obtain ⟨b,rfl,f⟩ := hq
  let t : Stage n := ⟨s.v+1,.gate s.net a b⟩
  refine ⟨t,(s.v+1,false),?_,rfl,?_,newWire,?_,?_⟩
  · simp [t,Stage.data,join,gates]
  · intro p L h
    obtain ⟨l,rfl,g⟩ := h
    refine ⟨l.shift,shift _,fun x => ?_⟩
    rw [Lit.val_shift]
    exact g x
  · rfl
  · intro x
    change (a.val false (s.net.run x) || b.val false (s.net.run x)) = true ↔ _
    rw [Bool.or_eq_true,e,f]

def invert (z : Acc) : Acc := (z.1,Gates.flip z.2)

def both (d : Data) (p q : Literal) := invert (join d (Gates.flip p) (Gates.flip q))

theorem conj (hp : s.Has p L) (hq : s.Has q K) :
    ∃ t : Stage n, ∃ r : Literal, both s.data p q = (t.data,r) ∧ t.v = s.v+1 ∧
      t.Has r (fun x => L x ∧ K x) := by
  obtain ⟨t,r,e,h,_,v⟩ := disj hp.neg hq.neg
  refine ⟨t,Gates.flip r,by rw [both,e]; rfl,h,?_⟩
  simpa only [not_or,not_not] using v.neg

open Fast in
theorem fast_flip : Fast Gates.flip := fst.pair snd.neg

open Fast in
theorem fast_invert : Fast invert := fst.pair (fast_flip.comp snd)

open Fast in
theorem fast_join : Fast (fun x : Data × Gate => join x.1 x.2.1 x.2.2) := by
  have v : Fast (fun x : Data × Gate => x.1.1 + 1) := inc.comp (fst.comp fst)
  exact (v.pair (Fast.push.comp (snd.pair (snd.comp fst)))).pair (v.pair (constBool false))

open Fast in
theorem fast_both : Fast (fun x : Data × Gate => both x.1 x.2.1 x.2.2) :=
  fast_invert.comp (fast_join.comp (fst.pair ((fast_flip.comp (fst.comp snd)).pair
    (fast_flip.comp (snd.comp snd)))))

end Andreev.Machine.Builder
