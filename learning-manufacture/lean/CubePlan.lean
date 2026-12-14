module

public import CubeBranch

/-! Routing on a tree of binary and ternary rows. A binary
transition can consume a level without splitting at most every other step. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Mixed
open Words Function
open scoped Classical BigOperators

variable {n m : ℕ} {H : Host n m} {k : Fin m} {a : Fin 3} {u : Fin n}
  {X I : Type} {v : I → X → Bool} (P : Pattern H)
variable (j : Fin m) (R : ℕ) (w : Word v) (s : Seed n)
def initial (u : Fin n) : Packet v :=
  if u = H j 0 then ⟨1,w,(if P.bin j then s (H j 1) else s (H j 1)*s (H j 2))⁻¹⟩ else .fixed (s u)

def build : ℕ → Fin n → Packet v
  | 0,u => initial P j w s u
  | d+1,u =>
    if h : Nonempty (Place H j R u) then
      let g := Classical.choice h
      let f := kids (H g.row) g.parent
      child (build d (H g.row g.parent)) (P.bin g.row) g.parent (s (f 0)) (s (f 1)) g.pos
    else initial P j w s u

def packet (u : Fin n) := build P j R w s (Distance H j R u) u

theorem at_root (i : Fin 3) : packet P j R w s (H j i) = initial P j w s (H j i) := by
  rw [packet,base,build]

theorem idle (h : ¬ Nonempty (Place H j R u)) : packet P j R w s u = initial P j w s u := by
  unfold packet
  cases Distance H j R u <;> simp [build,h]

variable {j R}
theorem at_child (clean : Clean H j R) (e : Edge H j R k a) (i : Fin 2) :
    packet P j R w s (kids (H k) a i) =
      child (packet P j R w s (H k a)) (P.bin k) a (s (kids (H k) a 0)) (s (kids (H k) a 1)) i := by
  let g : Place H j R (kids (H k) a i) := ⟨k,a,i,e,rfl⟩
  have h := Nonempty.intro g
  rw [packet,level clean e,build,dite_eq_left h]
  simp only [singleton clean (Classical.choice h) g,g,packet]

def credit (j : Fin m) (R : ℕ) (u : Fin n) : ℕ :=
  if ∃ g : Place H j R u, P.bin g.row then 1 else 0

theorem credit_le : credit P j R u ≤ 1 := by unfold credit; split <;> decide

theorem lengths (clean : Clean H j R) (hw : w.length ≤ 2^(R/2)) (u : Fin n) :
    (packet P j R w s u).w.length ≤
      2^((R + credit P j R u - Distance H j R u)/2) := by
  generalize he : Distance H j R u = d
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases h : Nonempty (Place H j R u)
    · obtain ⟨⟨k,a,i,e,rfl⟩⟩ := h
      rw [at_child P w s clean e]
      rw [level clean e] at he
      have z := ih (Distance H j R (H k a)) (by omega) _ rfl
      refine (shrink _ _ _ _ _ _).trans ?_
      split
      · next b =>
        have first : credit P j R (H k a) = 0 := by
          unfold credit
          apply ite_eq_right
          rintro ⟨⟨l,c,t,f,u⟩,bg⟩
          have eq := P.separate l k bg b _ a u
          subst l
          have ac := e.unique clean f
          subst c
          exact Fin.succAbove_ne a t ((H k).injective u)
        have last : credit P j R (kids (H k) a i) = 1 :=
          ite_eq_left (show ∃ g : Place H j R (kids (H k) a i), P.bin g.row from
            ⟨⟨k,a,i,e,rfl⟩,b⟩)
        rw [last]
        rw [first] at z
        exact z.trans (Nat.pow_le_pow_right (by decide) (by omega))
      · have cr : credit P j R (H k a) ≤ 1 := credit_le P
        have le : 2^((R+credit P j R (H k a)-Distance H j R (H k a))/2) ≤
            2^((R+credit P j R (kids (H k) a i)-d)/2)*2 := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
    rw [idle P _ _ w s h,initial]
    split
    · next eq =>
        subst u
        rw [base] at he
        exact hw.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.zero_le _

theorem boundary (clean : Clean H j R) (hw : w.length ≤ 2^(R/2))
    (h : R < Distance H j R u) : packet P j R w s u = .fixed (s u) := by
  by_cases g : Nonempty (Place H j R u)
  · obtain ⟨⟨k,a,i,e,rfl⟩⟩ := g
    rw [level clean e] at h
    have d := lengths P w s clean hw (H k a)
    have cr : credit P j R (H k a) ≤ 1 := credit_le P
    rw [show (R+credit P j R (H k a)-Distance H j R (H k a))/2 = 0 by omega,pow_zero] at d
    rw [at_child P w s clean e]
    fin_cases i <;> simp [child,Packet.kid,Packet.branch,d]
  have ne : u ≠ H j 0 := by intro eq; rw [eq,base] at h; omega
  rw [idle P _ _ w s g,initial,ite_eq_right ne]

end GrowingDegree.Triple.Mixed
