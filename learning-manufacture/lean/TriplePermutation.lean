module

public import TriplePlan

/-! Recover masks by distance from the root, then expose the forced
values on every free variable. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open Words Function
open scoped Classical

variable {n m : ℕ} {H : Host n m} {j : Fin m} {R : ℕ}
  {X I : Type} {v : I → X → Bool} (w : Word v) (x : X)

def encode (H : Host n m) (j : Fin m) (R : ℕ) (s : Seed n) (u : Fin n) :=
  if u = H j 0 then s u else (packet H j R w s u).value x

theorem encoded_base (H : Host n m) (j : Fin m) (R : ℕ) (s : Seed n) (a : Fin 3) :
    encode w x H j R s (H j a) = s (H j a) := by
  unfold encode
  split
  · rfl
  · next h => rw [at_root,initial,ite_eq_right h,Packet.fixed_value]

theorem injective (clean : Clean H j R) : Injective (encode w x H j R) := by
  intro s t eq
  have root (a : Fin 3) : s (H j a) = t (H j a) := by
    simpa only [encoded_base] using congrFun eq (H j a)
  have both (u : Fin n) : s u = t u ∧ packet H j R w s u = packet H j R w t u := by
    generalize he : Distance H j R u = d
    induction d using Nat.strong_induction_on generalizing u with
    | h d ih =>
      by_cases g : Nonempty (Place H j R u)
      · obtain ⟨⟨k,a,i,e,rfl⟩⟩ := g
        rw [level clean e] at he
        have prev := (ih (Distance H j R (H k a)) (by omega) _ rfl).2
        let f := kids (H k) a
        have pair := Packet.recover (packet H j R w t (H k a)) a
          (s (f 0)) (s (f 1)) (t (f 0)) (t (f 1)) x (by
            intro l
            have z := congrFun eq (kids (H k) a l)
            rw [encode,encode,ite_eq_right (nonroot clean e l),ite_eq_right (nonroot clean e l),
              at_child w s clean e,at_child w t clean e,prev] at z
            exact z)
        have same (l : Fin 2) : s (kids (H k) a l) = t (kids (H k) a l) := by
          fin_cases l
          · exact pair.1
          exact pair.2
        refine ⟨same i,?_⟩
        rw [at_child w s clean e,at_child w t clean e,prev,same 0,same 1]
      rw [idle _ _ _ w s g,idle _ _ _ w t g]
      by_cases ne : u = H j 0
      · subst u; simp [initial,root]
      have h := congrFun eq u
      rw [encode,encode,ite_eq_right ne,ite_eq_right ne,idle _ _ _ w s g,idle _ _ _ w t g,
        initial,initial,ite_eq_right ne,ite_eq_right ne,Packet.fixed_value,Packet.fixed_value] at h
      simp [initial,ne,h]
  exact funext fun u => (both u).1

def perm (clean : Clean H j R) : Equiv.Perm (Seed n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injective w x clean))

def Far (H : Host n m) (j : Fin m) (R : ℕ) (π : Pin n) :=
  ∀ u, Near H j ∅ (R+1) u → free π u

variable {π : Pin n} (s : Seed n)

def actual (clean : Clean H j R) (π : Pin n) :=
  applyPin π (force H π j (perm w x clean s) (run w x))

theorem inside (clean : Clean H j R) (far : Far H j R π) (u)
    (near : Near H j ∅ (R+1) u) :
    actual w x s clean π u = (packet H j R w s u).value x := by
  have z (i : Fin 3) : applyPin π (perm w x clean s) (H j i) = s (H j i) := by
    rw [read_free (far _ (.root i))]
    exact encoded_base w x H j R s i
  rw [actual,read_free (far u near),force]
  by_cases e : u = H j 0
  · subst u
    rw [update_self,offset,z,z,at_root,initial,ite_eq_left rfl]
    simp [Packet.value]
  rw [update_of_ne e]
  change encode w x H j R s u = _
  rw [encode,ite_eq_right e]

theorem outside (clean : Clean H j R) (far : Far H j R π) (hw : w.length ≤ 2^R)
    {u} (h : R < Distance H j R u) :
    actual w x s clean π u = applyPin π s u := by
  have ne : u ≠ H j 0 := by intro e; rw [e,base] at h; omega
  rw [actual,force,commute_pin (far _ (.root 0)),update_of_ne ne]
  have z : perm w x clean s u = s u := by
    change encode w x H j R s u = _
    rw [encode,ite_eq_right ne,boundary w s clean hw h,Packet.fixed_value]
  cases π with
  | none => exact z
  | some p =>
    by_cases g : u = p.1
    · simp [applyPin,g]
    rw [applyPin,applyPin,update_of_ne g,update_of_ne g,z]

end GrowingDegree.Triple
