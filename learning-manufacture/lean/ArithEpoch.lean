module

public import ArithLower

/-! An epoch fixes one coordinate basis and a layered bit program.
A switch fires at the first state and clock satisfying the stopping
predicate, or at the horizon. Both the time and exit state are retained. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time

structure Epoch (I V Q : Type) [AddCommGroup V] [Module F V] where
  basis : (I → F) ≃ₗ[F] V
  program : Program I F Q
  stop : ℕ → Q → Prop

abbrev Exit (Q : Type) (T : ℕ) := Fin (T+1) × Q

namespace Epoch
variable {I V Q : Type} [AddCommGroup V] [Module F V] (P : Epoch I V Q)

def switch (T : ℕ) (x : V) (t : ℕ) :=
  t = T ∨ P.stop t (P.program.state (P.basis.symm x) t)

theorem stops (T : ℕ) (x : V) : ∃ t, P.switch T x t := ⟨T,Or.inl rfl⟩

def result (T : ℕ) (x : V) : Exit Q T :=
  let t := Nat.find (P.stops T x)
  (⟨t,Nat.lt_succ_of_le (Nat.find_min' (P.stops T x) (show P.switch T x T from Or.inl rfl))⟩,
    P.program.state (P.basis.symm x) t)

def endsAt {T : ℕ} (x : V) (y : Exit Q T) :=
  (∀ t < y.1.val, ¬ P.stop t (P.program.state (P.basis.symm x) t)) ∧
  P.program.state (P.basis.symm x) y.1.val = y.2 ∧ (y.1.val = T ∨ P.stop y.1.val y.2)

theorem ends_iff {T : ℕ} (x : V) (y : Exit Q T) :
    P.endsAt x y ↔ y = P.result T x := by
  let t := Nat.find (P.stops T x)
  have he : P.switch T x t := Nat.find_spec (P.stops T x)
  constructor
  · rintro ⟨h,hq,hs⟩
    have hu : t ≤ y.1.val := Nat.find_min' (P.stops T x) (by unfold switch; rw [hq]; exact hs)
    have hl : y.1.val ≤ t := by
      by_contra! hh
      rcases he with he | he
      · omega
      exact h t hh he
    have ht := le_antisymm hl hu
    exact Prod.ext (Fin.ext ht) (by rw [ht] at hq; exact hq.symm)
  rintro rfl
  refine ⟨?_,rfl,he⟩
  intro u hu h
  exact Nat.find_min (P.stops T x) hu (Or.inr h)

end Epoch

end Arithmetic
