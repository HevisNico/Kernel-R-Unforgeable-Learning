module

public import ArithLayerPairs

/-! Global unambiguity coexists with exponentially many distinct
supports over the first half on the all-zero input. The count is exact. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered.Pairs
variable {r : ℕ}

def selected (g : Fin r → Bool) := univ.image (fun i => (i,g i))

theorem selected_injective : Function.Injective (selected (r := r)) := by
  intro g h he
  funext i
  have hm : (i,g i) ∈ selected h := he ▸ (mem_image_of_mem _ (mem_univ i) :
    (i,g i) ∈ selected g)
  simpa [selected,eq_comm] using hm

theorem first_half (r : ℕ) :
    (program r).supports 0 0 () r () = univ.image (selected (r := r)) := by
  ext s
  rw [supports,mem_filter,mem_image,walk_iff,and_iff_right (mem_univ s)]
  constructor
  · rintro ⟨a,ha,hs⟩
    have he (i : Fin r) : ∃ b, a i = some ((i,b),0) := (first i _).mp (ha i).1
    choose g hg using he
    refine ⟨g,mem_univ _,?_⟩
    ext j
    simp [selected,hs,hg,reads,eq_comm]
  rintro ⟨g,_,rfl⟩
  refine ⟨fun i => some ((i,g i),0),fun i => ⟨(first i _).mpr ⟨g i,rfl⟩,rfl⟩,?_⟩
  intro j
  simp [selected,reads,eq_comm]

theorem unambiguous (r : ℕ) :
    (∀ x, (program r).accepts x ↔ ∃! a : Fin (r+r) → Label r, (program r).walk x a) ∧
    ((program r).supports 0 0 () r ()).card = 2^r := by
  constructor
  · intro x
    constructor
    · rintro ⟨⟨⟩,_,s,h⟩
      obtain ⟨a,ha,_⟩ := ((program r).walk_iff x _ _).mp h
      exact ⟨a,ha,fun b hb => ((complete x b).mp hb).1.trans ((complete x a).mp ha).1.symm⟩
    rintro ⟨a,ha,_⟩
    refine ⟨(),trivial,univ.biUnion (fun i => reads (a i)),
      ((program r).walk_iff x _ _).mpr ⟨a,ha,?_⟩⟩
    simp
  rw [first_half,card_image_of_injective _ selected_injective,card_univ]
  simp

end Layered.Pairs

end Arithmetic
