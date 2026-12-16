module

public import ArithReplay

/-! Polynomial slots use only the layer, state and earlier polynomial replies
to select a question. Ordinary slots can ignore the bit for an idle step.
After the budget is used, only ordinary slots are available. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time

structure Interleaved (I Q : Type) where
  start : Q
  asks : ℕ → Q → List F → Bool
  address : ℕ → Q → List F → I
  question : ℕ → Q → List F → (I → F) → F
  degree : ∀ t q l, DegreeAtMost Four (question t q l)
  step : ℕ → Q → List F → F → Q

namespace Interleaved
variable {I Q : Type} {T : ℕ} (D : Interleaved I Q) (a : ℕ)

def replies (l : List (Entry Q T)) := l.map (·.2.2)

def truth (x : I → F) : Source Q T := fun t q l => D.question t.val q (replies l) x

def advance (o : Source Q T) (t : ℕ) (s : Q × Tape Q T a) (u : F) : Q × Tape Q T a :=
  if h : t < T ∧ s.2.val.length < a ∧ D.asks t s.1 (replies s.2.val) = true then
    let r := o ⟨t,h.1⟩ s.1 s.2.val
    (D.step t s.1 (replies s.2.val) r, ⟨(⟨t,h.1⟩,s.1,r)::s.2.val,h.2.1⟩)
  else
    (D.step t s.1 (replies s.2.val) u,s.2)

def machine (o : Source Q T) : Program I F (Q × Tape Q T a) where
  start := (D.start,⟨[],Nat.zero_le _⟩)
  query t s := D.address t s.1 (replies s.2.val)
  step := D.advance a o

def run (T : ℕ) (x : I → F) : Q × Tape Q T a :=
  (D.machine a (D.truth x)).state x T

theorem advance_legal (o : Source Q T) (t : ℕ) (s : Q × Tape Q T a) (u : F)
    (h : legal o s.2.val) : legal o (D.advance a o t s u).2.val := by
  unfold advance
  split
  · exact ⟨h,rfl⟩
  exact h

theorem advance_transfer (o z : Source Q T) (t : ℕ) (s : Q × Tape Q T a) (u : F)
    (h : legal z (D.advance a o t s u).2.val) :
    legal z s.2.val ∧ D.advance a z t s u = D.advance a o t s u := by
  unfold advance at *
  by_cases ha : t < T ∧ s.2.val.length < a ∧ D.asks t s.1 (replies s.2.val) = true
  · simp only [dite_eq_left ha,legal] at h
    exact ⟨h.1,by simp only [dite_eq_left ha,h.2]⟩
  simp only [dite_eq_right ha] at h ⊢
  exact ⟨h,trivial⟩

end Interleaved

end Arithmetic
