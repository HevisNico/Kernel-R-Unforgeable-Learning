module

public import ArithLayerAssembly

/-! In width one the ordered list of labels specifies the entire
path. For a fixed list, membership in the tested set is equivalent
to testing that coordinate somewhere along the list. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered
variable {I : Type} [DecidableEq I] {T : ℕ} (D : Layered I Unit T)

def walk (x : I → F) {k : ℕ} (a : Fin k → Option (I × F)) :=
  ∀ i, D.step i.val () (a i) () ∧ agrees x (a i)

theorem walk_iff (x : I → F) (k : ℕ) (s : Finset I) :
    D.path x 0 () k () s ↔ ∃ a : Fin k → Option (I × F),
      D.walk x a ∧ ∀ j, j ∈ s ↔ ∃ i, j ∈ reads (a i) := by
  induction k generalizing s with
  | zero =>
    simp [path,walk,Finset.ext_iff]
  | succ k ih =>
    constructor
    · rintro ⟨⟨⟩,b,r,h,he,hx,rfl⟩
      obtain ⟨a,hw,hs⟩ := (ih r).mp h
      refine ⟨Fin.snoc a b,?_,?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last => simpa using And.intro he hx
        | cast i => simpa using hw i
      intro j
      simp only [mem_union,hs,Fin.exists_fin_succ',Fin.snoc_last,Fin.snoc_castSucc]
    rintro ⟨a,ha,hs⟩
    let r := univ.biUnion (fun i : Fin k => reads (a i.castSucc))
    have hr (j : I) : j ∈ r ↔ ∃ i : Fin k, j ∈ reads (a i.castSucc) := by simp [r]
    have he := ha (Fin.last k)
    refine ⟨(),a (Fin.last k),r,(ih r).mpr ⟨fun i => a i.castSucc,fun i => ha i.castSucc,hr⟩,
      by simpa using he.1,he.2,?_⟩
    ext j
    rw [hs,mem_union,hr,Fin.exists_fin_succ']

end Layered

end Arithmetic
