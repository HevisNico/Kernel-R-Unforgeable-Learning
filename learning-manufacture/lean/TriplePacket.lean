module

public import CubeChains
public import ThreeCycleWords
public import Mathlib.Tactic.Linarith

/-! The two child packets of a ternary row. When one letter remains
the children are constants, so no varying value crosses the boundary. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open Words

variable {X I : Type} {v : I → X → Bool}

structure Packet (v : I → X → Bool) where
  l : A
  w : Word v
  r : A

namespace Packet

def value (p : Packet v) (x : X) := p.l * run p.w x * p.r
def fixed (a : A) : Packet v := ⟨a,[],1⟩
@[simp] theorem fixed_value (a : A) (x : X) : (fixed (v := v) a).value x = a := by
  simp [fixed,value,run]

def front (w : Word v) := (reverseInv w).take (w.length / 2)
def back (w : Word v) := (reverseInv w).drop (w.length / 2)

theorem split (w : Word v) (x : X) : run (front w) x * run (back w) x = (run w x)⁻¹ := by
  rw [← Words.append,front,back,List.take_append_drop,reverse_run]

def branch (p : Packet v) (a : Fin 3) (s t : A) : Packet v × Packet v :=
  if p.w.length ≤ 1 then (fixed s,fixed t)
  else if a = 0 then (⟨p.r⁻¹,front p.w,s⟩,⟨s⁻¹,back p.w,t⟩)
  else if a = 1 then (⟨s,back p.w,p.l⁻¹⟩,⟨p.r⁻¹,front p.w,t⟩)
  else (⟨s,front p.w,t⁻¹⟩,⟨t,back p.w,p.l⁻¹⟩)

def kid (p : Packet v) (a : Fin 3) (s t : A) (i : Fin 2) :=
  if i = 0 then (p.branch a s t).1 else (p.branch a s t).2

theorem shrink (p : Packet v) (a : Fin 3) (s t : A) (i : Fin 2) :
    (p.kid a s t i).w.length ≤ (p.w.length+1)/2 := by
  have u : (front p.w).length ≤ (p.w.length+1)/2 := by
    simp [front,reverseInv]; omega
  have g : (back p.w).length ≤ (p.w.length+1)/2 := by
    simp [back,reverseInv]; omega
  unfold kid branch
  split_ifs <;> first | exact u | exact g | exact Nat.zero_le _

theorem recover (p : Packet v) (a : Fin 3) (s t u w : A) (x : X)
    (h : ∀ i, (p.kid a s t i).value x = (p.kid a u w i).value x) : s = u ∧ t = w := by
  have l := h 0
  have r := h 1
  by_cases b : p.w.length ≤ 1
  · simpa [kid,branch,b] using And.intro l r
  fin_cases a <;> simp [kid,branch,b,value] at l r
  · subst u; exact ⟨rfl,by simpa using r⟩
  · exact ⟨l,r⟩
  · subst w; exact ⟨by simpa using l,rfl⟩

theorem map_single {f : X → A} (h : Single v f) (g : A → A) :
    Single v (fun x => g (f x)) := by
  rcases h with ⟨a,ha⟩|⟨i,u,hu⟩
  · exact .inl ⟨g a,fun x => congrArg g (ha x)⟩
  exact .inr ⟨i,g ∘ u,fun x => congrArg g (hu x)⟩

theorem short (p : Packet v) (h : p.w.length ≤ 1) : Single v p.value := by
  apply map_single (f := run p.w) _ (fun z => p.l*z*p.r)
  cases e : p.w with
  | nil => exact .inl ⟨1,by simp [run]⟩
  | cons a t =>
    rw [e,List.length_cons] at h
    have z : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst t
    rw [show run [a] = a.val by funext x; simp [run]]; exact a.property

def ordered (a : Fin 3) (z u w : A) :=
  if a = 0 then z*u*w else if a = 1 then u*z*w else u*w*z

theorem visible (p : Packet v) (a : Fin 3) (s t : A) :
    Single v (fun x => ordered a (p.value x) ((p.kid a s t 0).value x)
      ((p.kid a s t 1).value x)) := by
  by_cases b : p.w.length ≤ 1
  · simpa [kid,branch,b] using map_single (p.short b) (fun z => ordered a z s t)
  left
  fin_cases a
  · refine ⟨p.l*t,fun x => ?_⟩
    simp [ordered,kid,branch,b,value]
    exact GroupMasks.hidden _ _ _ _ _ _ _ (by rw [mul_assoc,split,mul_inv_cancel])
  · refine ⟨s*t,fun x => ?_⟩
    simp [ordered,kid,branch,b,value]
    exact GroupMasks.hidden _ _ _ _ _ _ _ (GroupMasks.rotate _ _ _ (split p.w x)).2
  · refine ⟨s*p.r,fun x => ?_⟩
    simp [ordered,kid,branch,b,value]
    exact GroupMasks.hidden _ _ _ _ _ _ _ (GroupMasks.rotate _ _ _ (split p.w x)).1

end Packet
end GrowingDegree.Triple
