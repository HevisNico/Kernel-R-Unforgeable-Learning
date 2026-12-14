module

public import TriSumPlan

/-! Projecting all visible rows of a labelled ball. Rows outside the ball
may share arbitrary boundary vertices. The only constraint there is that
each occurrence is idle or beyond the last active level. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Masks
open scoped Classical BigOperators

variable {n m : ℕ}

inductive Covered (P : Plan n) (H : Host n m) (k : Fin m) : Prop
  | linear (p : Fin n) (a : Fin 4 → Fin n)
      (shape : ∀ z, eval H z k = tri (z p) (z (a 0)) (z (a 1)) (z (a 2)) (z (a 3)))
      (kids : ∀ i, P.origin (a i) = .lin p a i)
  | product (p b : Fin n) (a : Fin 3 → Fin n)
      (shape : ∀ z, eval H z k = tri (z (a 0)) (z (a 1)) (z (a 2)) (z p) (z b))
      (kids : ∀ i, P.origin (a i) = .prod p b a i)
  | outside (far : ∀ i, P.origin (H k i) = .idle ∨ P.height < P.level (H k i))

structure Fits (P : Plan n) (H : Host n m) (pin : Pin n) (j : Fin m) : Prop where
  start : P.start = H j 0
  root : P.origin (H j 0) = .root
  other : ∀ i, i ≠ 0 → P.origin (H j i) = .idle
  unpinned : ∀ i, P.origin i ≠ .idle → free pin i
  reserved : ∀ i p b a k, P.origin i = .prod p b a k → free pin b
  cover : ∀ k, k ≠ j → Covered P H k

namespace Fits
variable {P : Plan n} {H : Host n m} {pin : Pin n} {j : Fin m}
    (fit : Fits P H pin j) {I X : Type} (f : Signal I) (v : I → X → Bool) (s : Seed n)

def key (H : Host n m) (pin : Pin n) (j : Fin m) (s : Seed n) (i : Fin n) :=
  if i = H j 0 then offset H pin j s else applyPin pin s i

def actual (P : Plan n) (H : Host n m) (pin : Pin n) (j : Fin m)
    (x : X) := applyPin pin (force H pin j (P.perm f v x s) (f.run v x))

include fit

theorem unfixed : free pin (H j 0) := fit.unpinned _ (by rw [fit.root]; simp)

theorem idle_value (x : X) (i : Fin n) (h : P.origin i = .idle) :
    applyPin pin (P.perm f v x s) i = applyPin pin s i := by
  have eq : P.perm f v x s i = s i := by
    change ((P.task f s i).run v x ^^ s i) = s i
    rw [P.idle f s h]; simp [Signal.run]
  cases pin with
  | none => exact eq
  | some pb =>
    obtain ⟨p,b⟩ := pb
    by_cases e : i = p
    · simp [applyPin,e]
    rw [applyPin,applyPin,Function.update_of_ne e,Function.update_of_ne e,eq]

theorem value (x : X) (i : Fin n) :
    actual f v s P H pin j x i = ((P.task f s i).run v x ^^ key H pin j s i) := by
  unfold actual force key
  rw [commute_pin fit.unfixed]
  by_cases e : i = H j 0
  · subst i
    have off : offset H pin j (P.perm f v x s) = offset H pin j s := by
      simp only [offset, fit.idle_value f v s x _ (fit.other 1 (by decide)),
        fit.idle_value f v s x _ (fit.other 2 (by decide)),
        fit.idle_value f v s x _ (fit.other 3 (by decide)),
        fit.idle_value f v s x _ (fit.other 4 (by decide))]
    rw [Function.update_self,off,P.root f s fit.root,ite_eq_left rfl]
  rw [Function.update_of_ne e,ite_eq_right e]
  by_cases h : P.origin i = .idle
  · rw [fit.idle_value f v s x i h,P.idle f s h]; simp [Signal.run]
  rw [read_free (fit.unpinned i h),read_free (fit.unpinned i h)]
  rfl

theorem fresh_key {i} (h : P.origin i ≠ .root) (u : free pin i) :
    key H pin j s i = s i := by
  have e : i ≠ H j 0 := fun eq => h (eq.symm ▸ fit.root)
  rw [key,ite_eq_right e,read_free u]

theorem visible (ok : feasible (P.tree s) P.height f.depth P.start) (k : Fin m) (ne : k ≠ j) :
    Poly v 1 (fun x => eval H (actual f v s P H pin j x) k) := by
  cases fit.cover k ne with
  | linear p a shape kids =>
    have keyeq (i) : key H pin j s (a i) = s (a i) :=
      fit.fresh_key s (by rw [kids]; simp) (fit.unpinned _ (by rw [kids]; simp))
    simp only [shape,fit.value f v s, keyeq,P.lin f s (kids 0),P.lin f s (kids 1),
      P.lin f s (kids 2),P.lin f s (kids 3)]
    exact Signal.hidden_linear _ _ _ _ _ _ _
  | product p b a shape kids =>
    have keyeq (i) : key H pin j s (a i) = s (a i) :=
      fit.fresh_key s (by rw [kids]; simp) (fit.unpinned _ (by rw [kids]; simp))
    have hb := (P.product _ _ _ _ _ (kids 0)).2.2.2.1
    have beq := fit.fresh_key s (by rw [hb]; simp) (fit.reserved _ _ _ _ _ (kids 0))
    have hide := Signal.hidden_product v (P.task f s p) (key H pin j s p)
      (s (a 0)) (s (a 1)) (s (a 2)) (P.pick s p b a (P.task f s p).depth)
    rw [P.pick_bit] at hide
    simp only [shape,fit.value f v s,keyeq,beq,P.idle f s hb,Signal.run,Bool.false_xor,
      P.prod f s (kids 0), P.prod f s (kids 1), P.prod f s (kids 2)]
    exact hide
  | outside far =>
    have eq (i) : P.task f s (H k i) = .fixed false :=
      (far i).elim (P.idle f s) (P.boundary f s ok _)
    simp only [eval,fit.value f v s,eq,Signal.run,Bool.false_xor]
    exact .weaken (by decide : 0 ≤ 1) (.const _)

end Fits
end GrowingDegree.TriSum
