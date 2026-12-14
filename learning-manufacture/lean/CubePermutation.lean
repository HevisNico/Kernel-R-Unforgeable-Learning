module

public import CubeConditional

/-! Recover the independent coins for a fixed word input. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Mixed
open Words Function
open scoped Classical BigOperators

variable {n m : ℕ} {H : Host n m} {j k : Fin m} {R : ℕ} {a : Fin 3} {u : Fin n}
  {X I : Type} {v : I → X → Bool} (P : Pattern H)
variable (w : Word v) (x : X)

def encode (j : Fin m) (R : ℕ) (s : Seed n) (u : Fin n) :=
  if u = H j 0 then s u else (packet P j R w s u).value x

theorem encoded_base (j : Fin m) (R : ℕ) (s : Seed n) (a : Fin 3) :
    encode P w x j R s (H j a) = s (H j a) := by
  unfold encode
  split
  · rfl
  · next h => rw [at_root,initial,ite_eq_right h,Packet.fixed_value]

theorem injective (clean : Clean H j R) : Injective (encode P w x j R) := by
  intro s t eq
  have root (a : Fin 3) : s (H j a) = t (H j a) := by
    simpa only [encoded_base] using congrFun eq (H j a)
  have both (u : Fin n) : s u = t u ∧ packet P j R w s u = packet P j R w t u := by
    generalize he : Distance H j R u = d
    induction d using Nat.strong_induction_on generalizing u with
    | h d ih =>
      by_cases g : Nonempty (Place H j R u)
      · obtain ⟨⟨k,a,i,e,rfl⟩⟩ := g
        rw [level clean e] at he
        have prev := (ih (Distance H j R (H k a)) (by omega) _ rfl).2
        let f := kids (H k) a
        have pair := recover (packet P j R w t (H k a)) (P.bin k) a
          (s (f 0)) (s (f 1)) (t (f 0)) (t (f 1)) x (by
            intro l
            have z := congrFun eq (kids (H k) a l)
            rw [encode,encode,ite_eq_right (nonroot clean e l),ite_eq_right (nonroot clean e l),
              at_child P w s clean e,at_child P w t clean e,prev] at z
            exact z)
        have same (l : Fin 2) : s (kids (H k) a l) = t (kids (H k) a l) := by
          fin_cases l
          · exact pair.1
          exact pair.2
        refine ⟨same i,?_⟩
        rw [at_child P w s clean e,at_child P w t clean e,prev,same 0,same 1]
      rw [idle P _ _ w s g,idle P _ _ w t g]
      by_cases ne : u = H j 0
      · subst u; simp [initial,root]
      have h := congrFun eq u
      rw [encode,encode,ite_eq_right ne,ite_eq_right ne,idle P _ _ w s g,idle P _ _ w t g,
        initial,initial,ite_eq_right ne,ite_eq_right ne,Packet.fixed_value,Packet.fixed_value] at h
      simp [initial,ne,h]
  exact funext fun u => (both u).1

def perm (clean : Clean H j R) : Equiv.Perm (Seed n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injective P w x clean))

variable (s : Seed n)

def actual (clean : Clean H j R) := force P j (perm P w x clean s) (run w x)

theorem inside (clean : Clean H j R) (u) :
    actual P w x s clean u = (packet P j R w s u).value x := by
  have z (i : Fin 3) : perm P w x clean s (H j i) = s (H j i) :=
    encoded_base P w x j R s i
  rw [actual,force]
  by_cases e : u = H j 0
  · subst u
    rw [update_self,offset,z,z,at_root,initial,ite_eq_left rfl]
    simp [Packet.value]
  rw [update_of_ne e]
  change encode P w x j R s u = _
  rw [encode,ite_eq_right e]

end GrowingDegree.Triple.Mixed
