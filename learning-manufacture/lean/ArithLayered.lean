module

public import ArithSupport

/-! A nondeterministic layer chooses any edge consistent with the
input. An edge either tests one coordinate or makes an unconditional
move. Beyond the horizon only idle moves remain. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
structure Layered (I Q : Type) (T : ℕ) where
  start : Q
  final : Q → Prop
  edge : ℕ → Q → Option (I × F) → Q → Prop

namespace Layered
variable {I Q : Type} [DecidableEq I] {T : ℕ} (D : Layered I Q T)

def reads : Option (I × F) → Finset I
  | none => ∅
  | some e => {e.1}

def agrees (x : I → F) : Option (I × F) → Prop
  | none => True
  | some e => x e.1 = e.2

def step (t : ℕ) (u : Q) (a : Option (I × F)) (v : Q) :=
  if t < T then D.edge t u a v else a = none ∧ v = u

def path (x : I → F) (t : ℕ) (q : Q) : ℕ → Q → Finset I → Prop
  | 0, z, s => z = q ∧ s = ∅
  | k+1, z, s => ∃ u a r, path x t q k u r ∧ D.step (t+k) u a z ∧
      agrees x a ∧ s = r ∪ reads a

theorem length {x : I → F} {t k : ℕ} {q z : Q} {s : Finset I}
    (h : D.path x t q k z s) : s.card ≤ k := by
  induction k generalizing z s with
  | zero => simp [path] at h; simp [h.2]
  | succ k ih =>
    obtain ⟨u,a,r,hp,_,_,rfl⟩ := h
    exact (card_union_le _ _).trans (Nat.add_le_add (ih hp) (by cases a <;> simp [reads]))

theorem transfer {x y : I → F} {t k : ℕ} {q z : Q} {s : Finset I}
    (h : D.path x t q k z s) (he : ∀ i ∈ s, x i = y i) : D.path y t q k z s := by
  induction k generalizing z s with
  | zero => exact h
  | succ k ih =>
    obtain ⟨u,a,r,hp,hu,ha,rfl⟩ := h
    refine ⟨u,a,r,ih hp (fun i hi => he i (mem_union_left _ hi)),hu,?_,rfl⟩
    cases a with
    | none => trivial
    | some e => exact (he e.1 (mem_union_right _ (mem_singleton_self _))).symm.trans ha

end Layered

end Arithmetic
