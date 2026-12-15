module

public import M2Circuit

/-! Parallel ternary evaluations, one branch per candidate output vector, and one-trit routing. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

namespace Circuit
variable {n e p : ℕ} {W R : Type} (C : Circuit n W R) {f : Vec n → Trit}

abbrev Nodes (e : ℕ) (W R : Type) := Fin e × (W ⊕ R)
abbrev ChecksAt (e : ℕ) (W R : Type) := Fin e × Test W R
abbrev Inputs (e n : ℕ) := Fin e × Fin n
abbrev Signals (e : ℕ) (W R : Type) := RVar (Nodes e W R) (ChecksAt e W R)
abbrev Gates (e n : ℕ) (W R : Type) := RGate (Nodes e W R) (ChecksAt e W R) (Inputs e n) (Fin e)

def board (e : ℕ) : Board (Nodes e W R) (ChecksAt e W R) (Inputs e n) (Fin e) where
  src j := ((j.1,(origin j.2).1),(origin j.2).2)
  dst j := ((j.1,(C.destCell j.2).1),(C.destCell j.2).2)
  input i z := ((i.1,.inl (C.input i.2)),code z)
  output i z := ((i,.inl C.output),code z)

def flat (x : Data e n) (i : Inputs e n) := x i.1 i.2

theorem solve (correct : C.Computes f) (x : Data e n) :
    ∃ v, (C.board e).Sat (flat x) (outputs f x) v ∧
      ∀ y w, (C.board e).Sat (flat x) y w → y = outputs f x ∧ w = v := by
  choose run spec using correct
  let v := fun i : Nodes e W R => C.choices (run (x i.1)) i.2
  refine ⟨v,⟨fun j => C.implies (spec (x j.1)).1 j.2,?_,?_⟩,?_⟩
  · intro i z
    change (if code (run (x i.1) (C.input i.2)) = code z then (1:ℕ) else 0) = _
    rw [(spec _).1.1]
    by_cases h : z = x i.1 i.2 <;> simp [code_inj.eq_iff,flat,h,eq_comm]
  · intro i
    change (if code (run (x i) C.output) = code (f (x i)) then (1:ℕ) else 0) = 1
    rw [(spec _).2.1,ite_eq_left rfl]
  rintro y w ⟨imp,read,pin⟩
  have eq (i : Fin e) : (fun t => w (i,t)) = C.choices (run (x i)) := by
    obtain ⟨z,gates⟩ := C.extract (v := fun t => w (i,t)) (fun j => imp (i,j))
    apply z.trans
    congr 1
    apply (spec _).2.2
    refine ⟨fun a => ?_,gates⟩
    have q := read (i,a) (x i a)
    have h : w (i,.inl (C.input a)) = code (x i a) := by
      by_contra b
      simp [Board.hit,board,flat,b] at q
    simp [readWire,h,code]
  refine ⟨?_,funext fun i => congrFun (eq i.1) i.2⟩
  funext i
  have h : w (i,.inl C.output) = code (y i) := by
    by_contra b
    have u := pin i
    simp [Board.hit,board,b] at u
  have a : w (i,.inl C.output) = code (run (x i) C.output) := congrFun (eq i) _
  exact (code_inj (h.symm.trans a)).trans (spec _).2.1

variable [NeZero p] (idx : Vec e ≃ ZMod p)

def family (i : ZMod p) := (C.board e).branch (idx.symm i)

def route (x : Data e n) (_ : ZMod p) : Equiv.Perm (Gates e n W R) := Board.turn (flat x)

omit [NeZero p] in
theorem check (correct : C.Computes f) (x : Data e n) :
    Checks (C.family idx) (route x) (idx (outputs f x)) := by
  obtain ⟨v,h,unique⟩ := C.solve correct x
  have eq (i : ZMod p) : shifted (C.family idx) (route x) i =
      (C.board e).wired (flat x) (idx.symm i) := rfl
  refine ⟨(C.board e).values v,?_,?_⟩
  · rw [eq,Equiv.symm_apply_apply]
    exact Board.realize h
  intro i w ok
  rw [eq] at ok
  obtain ⟨z,sat,rfl⟩ := Board.recover ok
  obtain ⟨a,b⟩ := unique _ _ sat
  exact ⟨by rw [← a,Equiv.apply_symm_apply],by rw [b]⟩

omit [NeZero p] in
theorem local_route [NeZero e] [NeZero n] :
    Routed (route (p := p) (e := e) (n := n) (W := W) (R := R)) := by
  intro i g
  rcases g with _|a|a|j|⟨⟨t,a⟩,b⟩|o
  all_goals first
    | exact ⟨0,0,fun _ _ _ => rfl⟩
    | exact ⟨t,a,fun x y h => by simp [route,Board.turn,flat,h]⟩

def compile [NeZero e] [NeZero n] (odd : p % 2 = 1) (correct : C.Computes f) :
    Template (Signals e W R) (Gates e n W R) e n p f :=
  ⟨C.family idx,route,idx,odd,local_route,C.check idx correct⟩

end Circuit

end ProbeBounds.Time.Deletion
