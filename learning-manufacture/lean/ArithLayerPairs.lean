module

public import ArithLayerWalk

/-! Choose a zero from each pair, merging after each choice, then
test every second coordinate for one. The second pass determines all
first-pass choices on a complete consistent path. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered.Pairs
variable {r : ℕ}

abbrev Bit (r : ℕ) := Fin r × Bool
abbrev Label (r : ℕ) := Option (Bit r × F)

def program (r : ℕ) : Layered (Bit r) Unit (r+r) where
  start := ()
  final _ := True
  edge t _ a _ :=
    if h : t < r then ∃ b, a = some ((⟨t,h⟩,b),0)
    else if h' : t-r < r then a = some ((⟨t-r,h'⟩,true),1)
    else False

theorem first (i : Fin r) (a : Label r) :
    (program r).step i.val () a () ↔ ∃ b, a = some ((i,b),0) := by
  simp [step,program,i.isLt,show i.val < r+r by omega]

theorem second (i : Fin r) (a : Label r) :
    (program r).step (r+i.val) () a () ↔ a = some ((i,true),1) := by
  simp [step,program,i.isLt]

def labels (r : ℕ) : Fin (r+r) → Label r :=
  Fin.addCases (fun i => some ((i,false),0)) (fun i => some ((i,true),1))

theorem complete (x : Bit r → F) (a : Fin (r+r) → Label r) :
    (program r).walk x a ↔ a = labels r ∧ ∀ i, x (i,false) = 0 ∧ x (i,true) = 1 := by
  constructor
  · intro h
    have h₁ (i : Fin r) : a (Fin.natAdd r i) = some ((i,true),1) ∧ x (i,true) = 1 := by
      obtain ⟨he,hx⟩ := h (Fin.natAdd r i)
      have ha := (second i _).mp he
      rw [ha] at hx
      exact ⟨ha,hx⟩
    have h₀ (i : Fin r) : a (i.castAdd r) = some ((i,false),0) ∧ x (i,false) = 0 := by
      obtain ⟨he,hx⟩ := h (i.castAdd r)
      obtain ⟨b,hb⟩ := (first i _).mp he
      rw [hb] at hx
      cases b
      · exact ⟨hb,hx⟩
      exact False.elim (zero_ne_one ((show x (i,true) = 0 from hx).symm.trans (h₁ i).2))
    refine ⟨?_,fun i => ⟨(h₀ i).2,(h₁ i).2⟩⟩
    funext j
    cases j using Fin.addCases with
    | left i => simpa [labels] using (h₀ i).1
    | right i => simpa only [labels,Fin.addCases_right] using (h₁ i).1
  rintro ⟨rfl,hx⟩ j
  cases j using Fin.addCases with
  | left i => simp [labels,first,agrees,(hx i).1]
  | right i =>
    rw [labels,Fin.addCases_right]
    exact ⟨(second i _).mpr rfl,(hx i).2⟩

end Layered.Pairs

end Arithmetic
