module

public import ArithLayerBlocks

/-! A boundary record includes the terminal vertex. Its family of
supports is empty at each block if this vertex is rejecting. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered
variable {I Q : Type} [Fintype I] [DecidableEq I] {T r l : ℕ} (D : Layered I Q T)

def accepts (x : I → F) := ∃ z, D.final z ∧ D.reaches x 0 D.start T z

def boundary (g : Fin r → Q) := Fin.cons (α := fun _ => Q) D.start g

def records (h : D.bounded l) (B : ℕ) (g : Fin r → Q) : BlockPaths I r B (2^l) where
  supports j x := if D.final (D.boundary g (Fin.last r)) then
    D.supports x (j.val*B) (D.boundary g j.castSucc) B (g j) else ∅
  length j x s hs := by
    split at hs
    · exact D.length (mem_filter.mp hs).2
    exact False.elim (notMem_empty _ hs)
  cap j x := by
    split
    · exact D.cap h _ _ _ _ _
    simp
  consistent j x y s hs he := by
    split at hs
    · rename_i hz
      rw [ite_eq_left hz]
      exact mem_filter.mpr ⟨mem_univ _,D.transfer (mem_filter.mp hs).2 he⟩
    exact False.elim (notMem_empty _ hs)

theorem record_iff (h : D.bounded l) (B : ℕ) (g : Fin r → Q) (hr : 0 < r) (x : I → F) :
    (D.records h B g).accepts x ↔ D.final (D.boundary g (Fin.last r)) ∧
      ∀ j : Fin r, D.reaches x (j.val*B) (D.boundary g j.castSucc) B (g j) := by
  by_cases hz : D.final (D.boundary g (Fin.last r))
  · simp only [BlockPaths.accepts,records,hz,↓reduceIte,supports,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨s,hs⟩ j
      exact ⟨s j,hs j⟩
    intro ht
    unfold reaches at ht
    choose s hs using ht
    exact ⟨s,hs⟩
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  simp [BlockPaths.accepts,records,hz]

theorem assemble (h : D.bounded l) (B : ℕ) (hr : 0 < r) (ht : T ≤ r*B) (x : I → F) :
    D.accepts x ↔ ∃ g : Fin r → Q, (D.records h B g).accepts x := by
  have he (z : Q) : D.reaches x 0 D.start T z ↔ D.reaches x 0 D.start (r*B) z := by
    apply exists_congr
    intro s
    simpa only [Nat.sub_zero,min_eq_right ht] using (D.trim x 0 D.start (r*B) z s).symm
  simp only [accepts,he,D.chain,Nat.zero_add,D.record_iff h B _ hr,boundary]
  constructor
  · rintro ⟨z,hz,g,rfl,hg⟩
    exact ⟨g,hz,hg⟩
  rintro ⟨g,hz,hg⟩
  exact ⟨_,hz,g,rfl,hg⟩

end Layered

end Arithmetic
