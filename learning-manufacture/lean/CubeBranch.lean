module

public import TripleProjection

/-! A binary row has a private third slot. Its coin is carried
unchanged and is ignored by the observed product. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Mixed
open Words
open scoped Classical
variable {n m : ℕ} {X I : Type} {v : I → X → Bool}

structure Pattern (H : Host n m) where
  bin : Fin m → Prop
  separate : ∀ k l, bin k → bin l → ∀ i j, H k i = H l j → k = l
  leaf : ∀ k, bin k → ∀ l i, H k 2 = H l i → k = l

def child (p : Packet v) (b : Prop) (a : Fin 3) (s t : A) (i : Fin 2) : Packet v :=
  if b then
    if i = 0 then
      if p.w.length ≤ 1 then .fixed s
      else if a = 0 then ⟨p.r⁻¹,reverseInv p.w,s⟩ else ⟨s,reverseInv p.w,p.l⁻¹⟩
    else .fixed t
  else p.kid a s t i

theorem recover (p : Packet v) (b : Prop) (a : Fin 3) (s t u w : A) (x : X)
    (h : ∀ i, (child p b a s t i).value x = (child p b a u w i).value x) :
    s = u ∧ t = w := by
  by_cases hb : b
  · have l := h 0
    have r := h 1
    simp [child,hb] at l r
    refine ⟨?_,r⟩
    split_ifs at l <;> first | simpa using l | simpa [Packet.value] using l
  exact Packet.recover p a s t u w x (by simpa [child,hb] using h)

def order (b : Prop) (a : Fin 3) (z u w : A) :=
  if b then (if a = 0 then z*u else u*z) else Packet.ordered a z u w

theorem single (p : Packet v) (b : Prop) (a : Fin 3) (s t : A) :
    Single v (fun x => order b a (p.value x) ((child p b a s t 0).value x)
      ((child p b a s t 1).value x)) := by
  by_cases hb : b
  · by_cases d : p.w.length ≤ 1
    · simpa [order,child,hb,d] using
        Packet.map_single (p.short d) (fun z => if a = 0 then z*s else s*z)
    left
    by_cases ha : a = 0
    · refine ⟨p.l*s,fun x => ?_⟩
      simp [order,child,hb,d,ha,Packet.value,reverse_run,mul_assoc]
    refine ⟨s*p.r,fun x => ?_⟩
    simp [order,child,hb,d,ha,Packet.value,reverse_run,mul_assoc]
  simpa [order,child,hb] using p.visible a s t

theorem shrink (p : Packet v) (b : Prop) (a : Fin 3) (s t : A) (i : Fin 2) :
    (child p b a s t i).w.length ≤
      if b then p.w.length else (p.w.length+1)/2 := by
  by_cases hb : b
  · simp only [child,ite_eq_left hb]
    split_ifs <;> simp [Packet.fixed,reverseInv]
  simpa [child,hb] using p.shrink a s t i

variable {H : Host n m} (P : Pattern H) {k j : Fin m} {R : ℕ} {a : Fin 3}

theorem active (e : Edge H j R k a) (b : P.bin k) : a ≠ 2 := by
  rintro rfl
  have g : ∀ {d u}, Near H j {k} d u → u = H k 2 → False := by
    intro d u h eq
    cases h with
    | root i => exact e.other (P.leaf k b j i eq.symm)
    | @step _ l fresh _ t _ => exact fresh (by simp [P.leaf k b l t eq.symm])
  exact g e.near rfl

end GrowingDegree.Triple.Mixed
