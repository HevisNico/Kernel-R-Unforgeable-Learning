module

public import ArithLayerPrefix
public import ArithLayerResidue

/-! It is enough to recognize square status on one complete block
of binary inputs. Values away from this block may be arbitrary. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered
variable {n j p S T l : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] (D : Layered (Fin n) Q T)

theorem low_block (hj : 0 < j) (c : ℕ) (a : ZMod p)
    (hw : Fintype.card Q ≤ 2^S) (h : D.bounded l)
    (hf : ∀ i : ℕ, i < 2^j → (IsSquare (a + (i : ZMod p)) ↔
      D.accepts (notationBits n (2^j*c+i)))) :
    Recognizes (I := Fin j) (residueBit a) S T l := by
  let f := fun x => if D.accepts x then (1:ℝ) else -1
  have he (x) : f x = 1 ↔ D.accepts x := by
    by_cases h' : D.accepts x <;> norm_num [f,h']
  have hu := (D.recognizes hw h he).prefix hj c
  intro r B hr hb ht
  obtain ⟨A,hA⟩ := hu r B hr hb ht
  refine ⟨A,fun x => ?_⟩
  rw [← hA,he,← Interleaved.embed_word,← hf _ (indexWord j x).isLt,
    residueBit,residue_is_square]
  change ((if IsSquare (a + encode p x) then (1:ℝ) else -1) = 1 ↔
    IsSquare (a + encode p x))
  by_cases hs : IsSquare (a + encode p x) <;> norm_num [hs]

end Layered

end Arithmetic
