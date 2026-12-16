module

public import AndreevBitMatrixRank

/-! # Reordering the field sites to match the gate numbering -/

@[expose] public section
namespace Andreev.BitProgram.Reorder
open Roots.Parameters

def index (v j : ℕ) := if j = 0 then 0 else v+1-j
def block (v offset : ℕ) (xs : List ℕ) :=
  List.ofFn fun i : Fin (v+1) => read xs (offset + index v i.val) 0

open Fast in
theorem fast_index : Fast (fun x : ℕ × ℕ => index x.1 x.2) :=
  (snd.eq zero).cond zero ((inc.comp fst).sub snd)

open Fast in
theorem fast : Fast (fun x : ℕ × ℕ × List ℕ => block x.1 x.2.1 x.2.2) :=
  (inc.comp fst).table ((snd.comp (snd.comp fst)).get
    ((fst.comp (snd.comp fst)).add (fast_index.comp ((fst.comp fst).pair snd))) zero)

variable {v p : ℕ}

theorem position (i : Var v) :
    index v (Clauses.index i) = ((finSuccEquiv v).symm i).val := by
  obtain ⟨j,rfl⟩ := (finSuccEquiv v).surjective i
  rw [Equiv.symm_apply_apply]
  cases j using Fin.cases with
  | zero => simp [index,Clauses.index]
  | succ j =>
    simp only [finSuccEquiv_succ, Clauses.index, index, Fin.val_succ]
    split <;> omega

theorem block_spec (v k : ℕ) (xs : List (ZMod p)) (a : Var v → ZMod p)
    (h : ∀ i, read xs (k + ((finSuccEquiv v).symm i).val) 0 = a i) :
    block v k (xs.map ZMod.val) = Factors.pack a := by
  unfold block Factors.pack
  congr 1
  funext j
  obtain ⟨i,rfl⟩ := (Factors.order v).surjective j
  rw [Equiv.symm_apply_apply, show ((Factors.order v) i).val = Clauses.index i from rfl,
    position, Enum.read_val, h]

theorem bases (v : ℕ) (xs : List (ZMod p)) :
    block v 0 (xs.map ZMod.val) = Factors.pack (Ordered.lookup (finSuccEquiv v).symm xs) := by
  apply block_spec
  intro i
  rw [zero_add]
  rfl

theorem left (v : ℕ) (xs : List (ZMod p)) :
    block v 0 (xs.map ZMod.val) =
      Factors.pack ((Ordered.lookup (slots v).symm xs) ∘ Sum.inl) := by
  apply block_spec
  intro i
  rw [zero_add]
  simp [Ordered.lookup, slots, read, finSumFinEquiv_apply_left]

theorem right (v : ℕ) (xs : List (ZMod p)) :
    block v (v+1) (xs.map ZMod.val) =
      Factors.pack ((Ordered.lookup (slots v).symm xs) ∘ Sum.inr) := by
  apply block_spec
  intro i
  simp [Ordered.lookup, slots, read, finSumFinEquiv_apply_right, add_comm]

end Andreev.BitProgram.Reorder
