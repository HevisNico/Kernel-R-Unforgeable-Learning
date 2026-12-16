module

public import AndreevMachineNet

/-! # Compiling a fixed local relation at a variable address

A template can inspect any fixed finite set of Boolean ports. Only
the signed literals at those ports depend on the input and address.
The number of gates per copy is bounded independently of both.
-/

@[expose] public section
namespace Andreev.Machine.Builder
open BitProgram BitProgram.Gates BitProgram.Clauses

abbrev Addr := Message × ℕ
abbrev Test (n : Message → ℕ) := ∀ x : Message, ℕ → Bits (n x) → Prop

def Builds (n m : Message → ℕ) (L : Test n) : Prop :=
  ∃ (f : Addr × Data → Acc) (d : ℕ), Fast f ∧
    ∀ x j, j < m x → ∀ s : Stage (n x), ∃ t : Stage (n x), ∃ r : Literal,
      f ((x,j),s.data) = (t.data,r) ∧ t.v ≤ s.v+d ∧ Ext s t ∧ t.Has r (L x j)

variable {n m : Message → ℕ} {L K : Test n}

theorem Builds.congr (h : Builds n m L)
    (e : ∀ x j b, L x j b ↔ K x j b) : Builds n m K := by
  have eq : L = K := funext fun x => funext fun j => funext fun b => propext (e x j b)
  exact eq ▸ h

theorem atom {p : Addr → Literal} (hp : Fast p)
    (h : ∀ x j, j < m x → (init (n x)).Has (p (x,j)) (L x j)) :
    Builds n m L := by
  refine ⟨_,0,Fast.snd.pair (hp.comp Fast.fst),fun x j hj s => ?_⟩
  exact ⟨s,_,rfl,le_rfl,Ext.refl _,base s _ _ (h x j hj)⟩

theorem Builds.const (n m : Message → ℕ) (P : Prop) :
    Builds n m (fun _ _ _ => P) := by
  classical
  have h : Builds n m (fun _ _ _ => decide P = true) :=
    atom (Fast.zero.pair (Fast.constBool (decide P))) (fun _ _ _ => flag _ _)
  exact h.congr fun _ _ _ => decide_eq_true_iff

theorem Builds.neg (h : Builds n m L) : Builds n m (fun x j b => ¬L x j b) := by
  obtain ⟨f,d,hf,g⟩ := h
  refine ⟨_,d,fast_invert.comp hf,fun x j hj s => ?_⟩
  obtain ⟨t,r,e,le,ext,hr⟩ := g x j hj s
  exact ⟨t,Gates.flip r,congrArg invert e,le,ext,hr.neg⟩

open Fast in
theorem Builds.or (hl : Builds n m L) (hk : Builds n m K) :
    Builds n m (fun x j b => L x j b ∨ K x j b) := by
  obtain ⟨f,d,hf,h⟩ := hl
  obtain ⟨g,e,hg,k⟩ := hk
  let next (z : Addr × Data) := g (z.1,(f z).1)
  have w : Fast next := hg.comp (fst.pair (fst.comp hf))
  refine ⟨_,d+e+1,fast_join.comp ((fst.comp w).pair
    ((snd.comp hf).pair (snd.comp w))),fun x j hj s => ?_⟩
  obtain ⟨t,p,eq,le,ext,hp⟩ := h x j hj s
  obtain ⟨u,q,eq',le',ext',hq⟩ := k x j hj t
  obtain ⟨v,r,ev,sz,more,hr⟩ := disj (ext' _ _ hp) hq
  refine ⟨v,r,?_,by omega,ext.trans (ext'.trans more),hr⟩
  simp only [next,eq,eq',ev]

theorem Builds.and (hl : Builds n m L) (hk : Builds n m K) :
    Builds n m (fun x j b => L x j b ∧ K x j b) :=
  (hl.neg.or hk.neg).neg.congr fun _ _ _ => by simp

variable {α : Type}

theorem Builds.allFinset (a : Finset α) {F : α → Test n}
    (h : ∀ i, Builds n m (F i)) : Builds n m (fun x j b => ∀ i ∈ a, F i x j b) := by
  classical
  induction a using Finset.induction_on with
  | empty => exact (Builds.const n m True).congr fun _ _ _ => by simp
  | @insert i s _ ih => exact ((h i).and ih).congr fun _ _ _ => by simp

theorem Builds.all [Fintype α] {F : α → Test n}
    (h : ∀ i, Builds n m (F i)) : Builds n m (fun x j b => ∀ i, F i x j b) :=
  (Builds.allFinset Finset.univ h).congr fun _ _ _ => by simp

theorem Builds.some [Fintype α] {F : α → Test n}
    (h : ∀ i, Builds n m (F i)) : Builds n m (fun x j b => ∃ i, F i x j b) :=
  (Builds.all (F := fun i x j b => ¬F i x j b) fun i => (h i).neg).neg.congr
    fun _ _ _ => by simp

/-- Finite truth tables suffice for every fixed transition predicate. -/
theorem localTest [Fintype α] (port : ∀ x : Message, ℕ → Bits (n x) → α → Bool)
    (h : ∀ i, Builds n m (fun x j b => port x j b i = true))
    (P : (α → Bool) → Prop) : Builds n m (fun x j b => P (port x j b)) := by
  classical
  have eq (a : α → Bool) (i : α) : Builds n m (fun x j b => port x j b i = a i) := by
    cases e : a i with
    | true => exact h i
    | false => exact (h i).neg.congr fun _ _ _ => by simp
  have test (a : α → Bool) : Builds n m (fun x j b => P a ∧ port x j b = a) :=
    (Builds.const n m (P a)).and ((Builds.all
      (F := fun i x j b => port x j b i = a i) (eq a)).congr fun _ _ _ => funext_iff.symm)
  exact (Builds.some (F := fun a x j b => P a ∧ port x j b = a) test).congr
    fun _ _ _ => by simp

end Andreev.Machine.Builder
