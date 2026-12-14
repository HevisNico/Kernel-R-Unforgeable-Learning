module

public import TriSumFormula
public import TriSumFibre

/-! Signals with an optional output negation at every gate. An inactive
child receives the constant zero signal and therefore just a fresh bit. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Words Masks

inductive Signal (I : Type) where
  | fixed (b : Bool)
  | leaf (i : I) (neg : Bool)
  | gate (a b : Signal I) (neg : Bool)

namespace Signal
variable {X I : Type} (v : I → X → Bool)

def run : Signal I → X → Bool
  | fixed b, _ => b
  | leaf i b, x => v i x ^^ b
  | gate a b l, x => (run a x && run b x) ^^ l

def depth : Signal I → ℕ
  | fixed _ | leaf _ _ => 0
  | gate a b _ => max a.depth b.depth + 1

def flip : Signal I → Signal I
  | fixed b => fixed (!b)
  | leaf i b => leaf i (!b)
  | gate a b l => gate a b (!l)

theorem compile {d f} (F : Formula v d f) :
    ∃ a : Signal I, a.depth ≤ d ∧ a.run v = f := by
  induction F with
  | input i => exact ⟨leaf i false,le_rfl,by funext x; simp [run]⟩
  | const b => exact ⟨fixed b,le_rfl,rfl⟩
  | pad _ ih =>
    obtain ⟨a,h,e⟩ := ih
    exact ⟨a,h.trans (Nat.le_succ _),e⟩
  | neg _ ih =>
    obtain ⟨a,h,rfl⟩ := ih
    refine ⟨a.flip,by cases a <;> exact h,?_⟩
    funext x
    cases a <;> simp [flip,run]
  | both _ _ ha hb =>
    obtain ⟨a,h,rfl⟩ := ha
    obtain ⟨b,k,rfl⟩ := hb
    exact ⟨gate a b false,Nat.succ_le_succ (max_le h k),by funext x; simp [run]⟩

def take (b : Bool) (a : Signal I) := if b then a else fixed false

def linearChild (r s : Bool) (t : Signal I) (i : Fin 4) : Signal I :=
  match t with
  | gate a b _ => match i with
    | 0 => a.take s
    | 1 => b.take r
    | 2 => a
    | 3 => b
  | _ => fixed false

def productChild (k : Option (Fin 3)) (t : Signal I) (i : Fin 3) : Signal I :=
  match t with
  | gate _ _ _ => if k = some i then t else fixed false
  | _ => fixed false

theorem linear_depth (r s : Bool) (t : Signal I) (i : Fin 4) :
    (t.linearChild r s i).depth ≤ t.depth - 1 := by
  cases t with
  | fixed | leaf => exact Nat.zero_le _
  | gate a b l =>
    fin_cases i <;> cases r <;> cases s <;> simp [linearChild,take,depth]

theorem literal (t : Signal I) (h : t.depth = 0) : Poly v 1 (t.run v) := by
  cases t with
  | fixed b => exact .weaken (by decide : 0 ≤ 1) (.const b)
  | leaf i b => exact .add (.coord i) (.weaken (by decide : 0 ≤ 1) (.const b))
  | gate => simp [depth] at h

theorem affine (t : Signal I) (h : t.depth = 0) (g : Bool → Bool) :
    Poly v 1 (fun x => g (t.run v x)) := by
  have eq : (fun x => g (t.run v x)) =
      (fun x => g false ^^ ((g false ^^ g true) && t.run v x)) := by
    funext x
    cases t.run v x <;> simp
  rw [eq]
  exact .add (.weaken (by decide : 0 ≤ 1) (.const _)) (.mul (.const _) (literal v t h))

theorem hidden_linear (t : Signal I) (l a b r s : Bool) :
    Poly v 1 (fun x => tri (t.run v x ^^ l)
      ((t.linearChild r s 0).run v x ^^ a) ((t.linearChild r s 1).run v x ^^ b)
      ((t.linearChild r s 2).run v x ^^ r) ((t.linearChild r s 3).run v x ^^ s)) := by
  by_cases h : t.depth = 0
  · have eq (i) : t.linearChild r s i = fixed false := by cases t <;> simp_all [depth,linearChild]
    simp only [eq,run,Bool.false_xor]
    exact affine v t h (fun u => tri (u ^^ l) a b r s)
  cases t with
  | fixed | leaf => exact (h rfl).elim
  | gate u w n =>
    have take_eq (z : Signal I) (b : Bool) (x : X) :
        (z.take b).run v x = (b && z.run v x) := by cases b <;> rfl
    simp only [linearChild,run,take_eq,Bool.xor_assoc]
    have mask (x : X) := linear_constant (u.run v x) (w.run v x) (n ^^ l) r s a b
    simp only [linear,Equiv.coe_fn_mk, Bool.xor_comm (x := a), Bool.xor_comm (x := b)] at mask
    simp_rw [mask]
    exact .weaken (by decide : 0 ≤ 1) (.const _)


private theorem product_eq (u l a b c : Bool) (k : Option (Fin 3)) :
    tri ((if k = some 0 then u else false) ^^ a)
      ((if k = some 1 then u else false) ^^ b)
      ((if k = some 2 then u else false) ^^ c) (u ^^ l) k.isSome = tri a b c l k.isSome := by
  revert u l a b c k
  decide

theorem hidden_product (t : Signal I) (l a b c : Bool) (k : Option (Fin 3)) :
    Poly v 1 (fun x => tri
      ((t.productChild k 0).run v x ^^ a) ((t.productChild k 1).run v x ^^ b)
      ((t.productChild k 2).run v x ^^ c) (t.run v x ^^ l) k.isSome) := by
  by_cases h : t.depth = 0
  · have eq (i) : t.productChild k i = fixed false := by cases t <;> simp_all [depth,productChild]
    simp only [eq,run,Bool.false_xor]
    exact affine v t h (fun u => tri a b c (u ^^ l) k.isSome)
  have e (i) (x : X) : (t.productChild k i).run v x =
      if k = some i then t.run v x else false := by
    cases t with
    | fixed | leaf => exact (h rfl).elim
    | gate => simp only [productChild]; split <;> rfl
  simp_rw [e,product_eq]
  exact .weaken (by decide : 0 ≤ 1) (.const _)

end Signal
end GrowingDegree.TriSum
