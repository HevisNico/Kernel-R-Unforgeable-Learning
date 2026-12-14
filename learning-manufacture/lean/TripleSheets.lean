module

public import TripleWalk
public import TripleGirth
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Four copies of each index give the rows, three copies give
the variables. Each of the twelve incidences is a permutation. -/
@[expose] public section
namespace GrowingDegree.Triple
open Cover

abbrev Sheets (X : Type) := Fin 4 → Fin 3 → Equiv.Perm X
abbrev Matching (n m : ℕ) := Fin m × Fin 3 ≃ Fin n × Fin 4

def Regular {n m} (H : Host n m) :=
  ∃ e : Matching n m, ∀ k a, (e (k,a)).1 = H k a

namespace Sheets
variable {X Y : Type} {q : ℕ}

def tag (i : Fin 4) (a : Fin 3) : Label :=
  (⟨3*(3*i.val+a.val),by omega⟩,0)

theorem tag_inj {i j : Fin 4} {a b : Fin 3} (h : tag i a = tag j b) :
    i = j ∧ a = b := by
  have g := congrArg (fun z : Label => z.1.val) h
  simp only [tag] at g
  omega

def Good (F : Sheets X) (bound : ℤ) :=
  ∀ x : X, ∃ (M : ℤ) (r c : X → Point), bound < M ∧ Same M (r x) start ∧
    ∀ i a y, Same M (c (F i a y)) (move (tag i a) (r y))

def copies (F : Sheets X) (d : ℕ) : Sheets (Fin d × X) :=
  fun i a => Equiv.prodCongr (Equiv.refl _) (F i a)

def join (F : Sheets X) (G : Sheets Y) : Sheets (X ⊕ Y) :=
  fun i a => Equiv.sumCongr (F i a) (G i a)

theorem Good.copies {F : Sheets X} {b : ℤ} (h : Good F b) (d : ℕ) :
    Good (Sheets.copies F d) b := by
  intro x
  obtain ⟨M,r,c,p,g,t⟩ := h x.2
  exact ⟨M,r ∘ Prod.snd,c ∘ Prod.snd,p,g,fun i a y => t i a y.2⟩

private theorem null (M : ℤ) (i : Label) : Same M (0,0) (move i (0,0)) := by
  simp [Same,move,delta,Int.ModEq]

theorem Good.join {F : Sheets X} {G : Sheets Y} {b : ℤ} (h : Good F b) (g : Good G b) :
    Good (Sheets.join F G) b := by
  intro x
  cases x with
  | inl x =>
    obtain ⟨M,r,c,p,u,t⟩ := h x
    refine ⟨M,Sum.elim r (fun _ => (0,0)),Sum.elim c (fun _ => (0,0)),p,u,?_⟩
    rintro i a (y|y)
    · exact t i a y
    exact null _ _
  | inr x =>
    obtain ⟨M,r,c,p,u,t⟩ := g x
    refine ⟨M,Sum.elim (fun _ => (0,0)) r,Sum.elim (fun _ => (0,0)) c,p,u,?_⟩
    rintro i a (y|y)
    · exact null _ _
    exact t i a y

variable (e : X ≃ Fin q) (F : Sheets X)

def index (d : ℕ) : Fin d × X ≃ Fin (d*q) :=
  (Equiv.prodCongr (Equiv.refl _) e).trans finProdFinEquiv

def row (k : Fin (4*q)) := (index e 4).symm k

def entry (k : Fin (4*q)) (a : Fin 3) :=
  index e 3 (a,F (row e k).1 a (row e k).2)

def host : Host (3*q) (4*q) := fun k =>
  ⟨entry e F k,fun _ _ h => congrArg Prod.fst ((index e 3).injective h)⟩

def matching : Matching (3*q) (4*q) where
  toFun z := (entry e F z.1 z.2,(row e z.1).1)
  invFun z :=
    let u := (index e 3).symm z.1
    (index e 4 (z.2,(F z.2 u.1).symm u.2),u.1)
  left_inv := by
    rintro ⟨k,a⟩
    simp [entry,row]
  right_inv := by
    rintro ⟨v,i⟩
    simp [entry,row]

theorem regular : Regular (host e F) := ⟨matching e F,fun _ _ => rfl⟩

def painting : Painting (host e F) where
  label k a := tag (row e k).1 a
  atRow := fun _ _ _ h => (tag_inj h).2
  atVertex := by
    intro k l a b h t
    obtain ⟨eq,rfl⟩ := tag_inj t
    change entry e F k a = entry e F l a at h
    unfold entry at h
    rw [eq] at h
    have g := (Prod.mk.inj ((index e 3).injective h)).2
    exact (index e 4).symm.injective (Prod.ext eq ((F _ _).injective g))

theorem clean {R : ℕ} (h : Good F (2*Chart.radius (2*(R+1)+1+1))) (j : Fin (4*q)) :
    Clean (host e F) j R := by
  obtain ⟨M,r,c,p,u,t⟩ := h (row e j).2
  let z : Node (3*q) (4*q) → Point := Sum.elim (fun k => r (row e k).2)
    (fun v => c ((index e 3).symm v).2)
  have st (k a) : Same M (z (.inr (host e F k a)))
      (move ((painting e F).label k a) (z (.inl k))) := by
    change Same M (c ((index e 3).symm (entry e F k a)).2) _
    rw [entry,Equiv.symm_apply_apply]
    exact t _ _ _
  exact (painting e F).clean (j := j) ⟨M,z,u,st⟩ p

end Sheets
end GrowingDegree.Triple
