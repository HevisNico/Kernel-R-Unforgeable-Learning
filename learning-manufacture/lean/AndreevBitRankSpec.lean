module

public import AndreevBitRank

/-! # The binary table program computes the rank in the original coordinates -/

@[expose] public section
namespace Andreev.BitProgram.Binary
open Module Submodule Elimination

variable {ι : Type} {n : ℕ} (E : ι ≃ Fin n)

def pack (x : ι → ZMod 2) : Row := List.ofFn fun i : Fin n => (x (E.symm i)).val

theorem read_pack (x : ι → ZMod 2) (j : Fin n) :
    read (pack E x) j.val 0 = (x (E.symm j)).val := read_table _ _ _

theorem pivot_spec (x : ι → ZMod 2) (hx : x ≠ 0) :
    ∃ j : Fin n, pivot n (pack E x) = j.val ∧ x (E.symm j) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have yes : test (pack E x,(E i).val) = true := by
    change x i ≠ 0 at hi
    simp [test, read_pack, hi]
  have lt : pivot n (pack E x) < n :=
    (first_before test _ (E i).isLt yes).trans_lt (E i).isLt
  let j : Fin n := ⟨_,lt⟩
  have hit : test (pack E x,j.val) = true := first_hit _ _ _ lt
  exact ⟨j,rfl,by simpa [test, read_pack] using hit⟩

theorem pivot_empty : pivot n (pack E 0) = n := by
  have le : pivot n (pack E 0) ≤ n := first_le _ _ _
  rcases le.eq_or_lt with h|h
  · exact h
  let j : Fin n := ⟨_,h⟩
  have hit : test (pack E 0,j.val) = true := first_hit _ _ _ h
  simp [test, read_pack] at hit

theorem clear_spec (x y : ι → ZMod 2) (i : Fin n) (hi : x (E.symm i) ≠ 0) :
    clear n (pack E x) (pack E y) i.val = pack E (clearRow E x (E.symm i) y) := by
  have one : x (E.symm i) = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi
  rw [clear, clear_eq]
  unfold pack
  congr 1
  funext j
  change entry (pack E x) (pack E y) i.val j.val = _
  rw [entry, read_pack, read_pack, read_pack, ← ZMod.val_mul, difference_val]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one, div_one]

theorem clear_empty (y : ι → ZMod 2) :
    clear n (pack E 0) (pack E y) n = pack E y := by
  rw [clear]
  have e : (fun j : Fin n => entry (pack E 0) (pack E y) n j.val) =
      fun j : Fin n => (y (E.symm j)).val := by
    funext j
    rw [entry, read_pack, read_pack (x := 0)]
    simp only [Pi.zero_apply, ZMod.val_zero, mul_zero, Nat.zero_mod]
    simpa using difference_val (y (E.symm j)) 0
  rw [e]
  rfl

def encode (b : ℕ) (rs : List (ι → ZMod 2)) : State := (rs.length,b,rs.map (pack E))

theorem step (x : ι → ZMod 2) (rs : List (ι → ZMod 2)) (b i : ℕ)
    (f : (ι → ZMod 2) → ι → ZMod 2) (eq : pivot n (pack E x) = i)
    (work : ∀ y, clear n (pack E x) (pack E y) i = pack E (f y)) :
    next n (encode E b (x::rs)) = encode E (b + if i < n then 1 else 0) (rs.map f) := by
  have firstRow : read (pack E x :: rs.map (pack E)) 0 [] = pack E x := rfl
  simp only [next, encode, List.length_cons, List.map_cons, firstRow, eq, Nat.add_sub_cancel,
    List.length_map, Prod.mk.injEq, true_and]
  apply List.ext_getElem (by simp)
  intro k hk _
  rw [List.length_ofFn] at hk
  simp only [List.getElem_ofFn, List.getElem_map, read, List.getElem?_cons_succ,
    List.getElem?_map]
  change clear n (pack E x) ((rs[k]?.map (pack E)).getD []) i = _
  rw [List.getElem?_eq_getElem hk]
  exact work _

variable [Fintype ι]

theorem iterate_spec (rs : List (ι → ZMod 2)) (b : ℕ) :
    ((next n)^[rs.length] (encode E b rs)).2.1 = b + finrank (ZMod 2) (space rs) := by
  induction rs using (measure (fun xs : List (ι → ZMod 2) => xs.length)).wf.induction generalizing b with
  | h rs ih =>
    cases rs with
    | nil =>
      have h : space ([] : List (ι → ZMod 2)) = ⊥ := by simp [space]
      rw [h, finrank_bot, Nat.add_zero]
      rfl
    | cons x rs =>
      rw [List.length_cons, Function.iterate_succ_apply]
      by_cases hx : x = 0
      · subst x
        rw [step E _ _ _ n id (pivot_empty E) (clear_empty E), List.map_id,
          Elimination.cons, span_singleton_eq_bot.mpr rfl, sup_bot_eq]
        simpa using ih rs (by exact Nat.lt_succ_self _) b
      obtain ⟨i,hi,hit⟩ := pivot_spec E x hx
      rw [step E _ _ _ i.val (clearRow E x (E.symm i)) hi (fun y => clear_spec E x y i hit),
        ← List.length_map (f := clearRow E x (E.symm i)) (as := rs), ih _ (by change (rs.map _).length < (x :: rs).length; simp),
        invariant E x (E.symm i), Rank.gain (outside E hit rs), ite_eq_left i.isLt]
      omega

theorem rank_spec (rs : List (ι → ZMod 2)) :
    rank (n,rs.length,rs.map (pack E)) = finrank (ZMod 2) (space rs) := by
  exact (iterate_spec E rs 0).trans (zero_add _)

end Andreev.BitProgram.Binary
