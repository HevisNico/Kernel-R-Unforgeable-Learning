module

public import TripleFibre
public import TriplePacket

/-! A root word sits in the first position. The other two root values
are fresh and determine its right mask. Every later row has two children. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open Words
open scoped Classical

variable {n m : ℕ} {H : Host n m} {j k : Fin m} {R : ℕ} {a : Fin 3} {u : Fin n}
  {X I : Type} {v : I → X → Bool}

def kids (w : Row n) (a : Fin 3) (i : Fin 2) := w (a.succAbove i)

structure Place (H : Host n m) (j : Fin m) (R : ℕ) (u : Fin n) where
  row : Fin m
  parent : Fin 3
  pos : Fin 2
  edge : Edge H j R row parent
  eq : kids (H row) parent pos = u

theorem singleton (clean : Clean H j R) (x y : Place H j R u) : x = y := by
  obtain ⟨k,a,i,e,h⟩ := x
  obtain ⟨l,b,t,f,g⟩ := y
  have kl := e.child_unique clean f (Fin.succAbove_ne a i) (Fin.succAbove_ne b t) (h.trans g.symm)
  subst l
  have ab := e.unique clean f
  subst b
  have it := Fin.succAbove_right_injective ((H k).injective (h.trans g.symm))
  subst t
  rfl

theorem level (clean : Clean H j R) (e : Edge H j R k a) (i : Fin 2) :
    Distance H j R (kids (H k) a i) = Distance H j R (H k a) + 1 :=
  e.increase clean (Fin.succAbove_ne a i)

theorem base (H : Host n m) (j : Fin m) (R : ℕ) (i : Fin 3) :
    Distance H j R (H j i) = 0 := Nat.eq_zero_of_le_zero ((Near.root (r := 0) i).dist _)

theorem nonroot (clean : Clean H j R) (e : Edge H j R k a) (i : Fin 2) :
    kids (H k) a i ≠ H j 0 := by
  intro eq
  have h := level clean e i
  rw [eq,base] at h
  omega

variable (H j R) (w : Word v) (s : Seed n)
def initial (u : Fin n) : Packet v :=
  if u = H j 0 then ⟨1,w,(s (H j 1)*s (H j 2))⁻¹⟩ else .fixed (s u)

def build : ℕ → Fin n → Packet v
  | 0,u => initial H j w s u
  | d+1,u =>
    if h : Nonempty (Place H j R u) then
      let g := Classical.choice h
      let f := kids (H g.row) g.parent
      (build d (H g.row g.parent)).kid g.parent (s (f 0)) (s (f 1)) g.pos
    else initial H j w s u

def packet (u : Fin n) := build H j R w s (Distance H j R u) u

theorem at_root (i : Fin 3) : packet H j R w s (H j i) = initial H j w s (H j i) := by
  rw [packet,base,build]

theorem idle (h : ¬ Nonempty (Place H j R u)) : packet H j R w s u = initial H j w s u := by
  unfold packet
  cases Distance H j R u <;> simp [build,h]

variable {H j R}
theorem at_child (clean : Clean H j R) (e : Edge H j R k a) (i : Fin 2) :
    packet H j R w s (kids (H k) a i) =
      (packet H j R w s (H k a)).kid a (s (kids (H k) a 0)) (s (kids (H k) a 1)) i := by
  let g : Place H j R (kids (H k) a i) := ⟨k,a,i,e,rfl⟩
  have h := Nonempty.intro g
  rw [packet,level clean e,build,dite_eq_left h]
  simp only [singleton clean (Classical.choice h) g,g,packet]

theorem lengths (clean : Clean H j R) (hw : w.length ≤ 2^R) (u : Fin n) :
    (packet H j R w s u).w.length ≤ 2^(R-Distance H j R u) := by
  generalize he : Distance H j R u = d
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases h : Nonempty (Place H j R u)
    · obtain ⟨⟨k,a,i,e,rfl⟩⟩ := h
      rw [at_child w s clean e]
      rw [level clean e] at he
      have z := ih (Distance H j R (H k a)) (by omega) _ rfl
      refine (Packet.shrink _ _ _ _ _).trans ?_
      have le : 2^(R-Distance H j R (H k a)) ≤ 2^(R-d)*2 := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [idle _ _ _ w s h,initial]
    split
    · next eq =>
        subst u
        rw [base] at he
        subst d
        exact hw
    exact Nat.zero_le _

theorem boundary (clean : Clean H j R) (hw : w.length ≤ 2^R)
    (h : R < Distance H j R u) : packet H j R w s u = .fixed (s u) := by
  by_cases g : Nonempty (Place H j R u)
  · obtain ⟨⟨k,a,i,e,rfl⟩⟩ := g
    rw [level clean e] at h
    have d := lengths w s clean hw (H k a)
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero] at d
    rw [at_child w s clean e]
    fin_cases i <;> simp [Packet.kid,Packet.branch,d]
  have ne : u ≠ H j 0 := by intro eq; rw [eq,base] at h; omega
  rw [idle _ _ _ w s g,initial,ite_eq_right ne]

end GrowingDegree.Triple
