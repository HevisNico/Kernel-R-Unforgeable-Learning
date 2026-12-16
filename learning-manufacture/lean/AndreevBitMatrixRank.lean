module

public import AndreevBitPreferred
public import AndreevBitBases

/-! # Constructing the binary matrices inside a probe -/

@[expose] public section
namespace Andreev.BitProgram
namespace Binary

def measure (n m : ℕ) (f : ℕ → ℕ → ℕ) :=
  rank (n,m,List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => f i.val j.val)

theorem fast_measure {A : Type} [Width A] {n m : A → ℕ} {f : (A × ℕ) × ℕ → ℕ}
    (hn : Fast n) (hm : Fast m) (hf : Fast f) :
    Fast (fun x => measure (n x) (m x) fun i j => f ((x,i),j)) :=
  fast.comp (hn.pair (hm.pair (hm.table ((hn.comp .fst).table hf))))

theorem measure_spec {ι : Type} [Fintype ι] {n m : ℕ} (E : ι ≃ Fin n)
    (rs : List (ι → ZMod 2)) (f : ℕ → ℕ → ℕ)
    (len : rs.length = m)
    (spec : ∀ (i : ℕ) (hi : i < rs.length) (j : Fin n), f i j.val = (rs[i] (E.symm j)).val) :
    measure n m f = (Elimination.run E rs).1 := by
  subst m
  rw [(Elimination.run_spec E rs).1, ← rank_spec E, measure]
  congr 3
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.length_ofFn] at hi
  rw [List.getElem_ofFn,List.getElem_map,pack]
  congr 1
  funext j
  exact spec _ hi j

end Binary

namespace Enum

variable {p v : ℕ}

theorem read_map {xs : List (ZMod p)} {i : ℕ} (hi : i < xs.length) :
    read (xs.map ZMod.val) i 0 = xs[i].val := by
  simp [read,hi]

theorem lookup (xs : List (ZMod p)) (i : Fin (v+1)) :
    read (xs.map ZMod.val) i.val 0 =
      (Ordered.lookup (finSuccEquiv v).symm xs (finSuccEquiv v i)).val := by
  rw [read_val, Ordered.lookup, Equiv.symm_apply_apply]
  rfl

theorem aux_lookup (xs : List (ZMod p)) (i : Fin (2*(v+1))) :
    read (xs.map ZMod.val) i.val 0 =
      (Ordered.lookup (Roots.Parameters.slots v).symm xs (Roots.Parameters.slots v i)).val := by
  rw [read_val, Ordered.lookup, Equiv.symm_apply_apply]
  rfl

end Enum
end Andreev.BitProgram
