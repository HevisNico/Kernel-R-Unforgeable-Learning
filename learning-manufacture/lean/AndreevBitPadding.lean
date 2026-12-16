module

public import AndreevBitForward
public import AndreevRate

/-! # Deterministic choice and evaluation of the padding polynomial -/

@[expose] public section
namespace Andreev.BitProgram.Pad
open Finset Polynomial
open Product (Entry Represents)

abbrev Input := (ℕ × ℕ) × Product.Data

def free (z : Input) (i : ℕ) :=
  !Local.marked (z.2,i) && !(Symbols.isPower z.2.1 z.1.1 i)

def chosen (z : Input) := take z.1.2 (free z)
def value (z : Input) (x : ℕ) :=
  prodMod z.2.1 z.2.1 fun i => if chosen z i then difference z.2.1 x i else 1

open Fast in
theorem fast_free : Fast (fun x : Input × ℕ => free x.1 x.2) := by
  have p : Fast (fun x : Input × ℕ => x.1.2.1) := fst.comp (snd.comp fst)
  have d : Fast (fun x : Input × ℕ => x.1.1.1) := fst.comp (fst.comp fst)
  have pow := p.any ((snd.comp fst).eq ((p.comp fst).powMod snd (d.comp fst)))
  exact (Local.fast_marked.comp ((snd.comp fst).pair snd)).neg.and pow.neg

theorem fast_chosen : Fast (fun x : Input × ℕ => chosen x.1 x.2) :=
  (Fast.snd.comp .fst).take' fast_free

open Fast in
theorem fast_value : Fast (fun x : Input × ℕ => value x.1 x.2) := by
  have p : Fast (fun x : Input × ℕ => x.1.2.1) := fst.comp (snd.comp fst)
  exact p.prod p ((fast_chosen.comp ((fst.comp fst).pair snd)).pick
    ((p.comp fst).diff (snd.comp fst) snd) (constNat 1))

variable {p D t k : ℕ} [Fact p.Prime] {a : List Entry} {P : (ZMod p)[X]}
    {B C : Finset (ZMod p)}

def reserved (p : ℕ) [NeZero p] (D m : ℕ) (a : List Entry) :=
  select p (chosen ((D,m),(p,a)))

theorem free_spec (h : Represents a P B C) (D m : ℕ) :
    select p (free ((D,m),(p,a))) = univ \ (special P B C ∪ powers (ZMod p) D) := by
  ext x
  simp only [mem_select, free, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Local.marked_spec h, Symbols.power_spec, mem_sdiff, mem_univ, true_and, mem_union,
    powers, mem_image, not_or, eq_comm (a := x)]

theorem reserved_spec (h : Represents a P B C) {ζ : ZMod p}
    (hd : 0 < D) (hz : IsPrimitiveRoot ζ D) (hs : (special P B C).card + 1 ≤ t)
    (lo : t ≤ k) (hi : k + (p-1)/D ≤ p) :
    t + (reserved p D (k-t) a).card = k ∧
      ∀ x ∈ reserved p D (k-t) a, x ∉ special P B C ∪ powers (ZMod p) D := by
  have cap := powers_bound hd hz
  rw [ZMod.card] at cap
  have room : k-t ≤ (univ \ (special P B C ∪ powers (ZMod p) D)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
    have := card_union_le (special P B C) (powers (ZMod p) D)
    omega
  obtain ⟨sub, num⟩ := select_take p (k-t) (free ((D,k-t),(p,a)))
  rw [free_spec h] at sub num
  rw [min_eq_left room] at num
  exact ⟨(congrArg (t + ·) num).trans (Nat.add_sub_of_le lo), fun _ hx => (mem_sdiff.mp (sub hx)).2⟩

theorem value_spec (D m : ℕ) (a : List Entry) (x : ZMod p) :
    value ((D,m),(p,a)) x.val = ((vanish (reserved p D m a)).eval x).val := by
  rw [vanish, eval_prod, reserved, select, prod_filter, ← (ZMod.finEquiv p).toEquiv.prod_comp]
  dsimp only [value]
  apply prod_val
  intro i
  have e : ((ZMod.finEquiv p).toEquiv i).val = i.val := fin_value i
  simp only [eval_sub, eval_X, eval_C, e]
  split
  · rw [← fin_value i, difference_val, ZMod.natCast_zmod_val]
    rfl
  · exact Nat.cast_one

def cell (z : Input) (x y : ℕ) :=
  if chosen z x then decide (y = 0)
  else someBelow z.2.1 fun u => Local.base (z.2,x) u && decide (value z x * u % z.2.1 = y)

def matrix (z : Input) : Verifier.Table :=
  List.ofFn fun i : Fin z.2.1 => List.ofFn fun j : Fin z.2.1 => cell z i.val j.val

open Fast in
theorem fast_cell : Fast (fun x : (Input × ℕ) × ℕ => cell x.1.1 x.1.2 x.2) := by
  have p : Fast (fun x : (Input × ℕ) × ℕ => x.1.1.2.1) :=
    fst.comp (snd.comp (fst.comp fst))
  have a : Fast (fun x : (Input × ℕ) × ℕ => (x.1.1.2,x.1.2)) :=
    (snd.comp (fst.comp fst)).pair (snd.comp fst)
  have f := fast_value.comp (fst (B := ℕ))
  exact (fast_chosen.comp fst).pick (snd.eq zero)
    (p.any ((Local.fast_base.comp ((a.comp fst).pair snd)).and
      ((((f.comp fst).mul snd).mod (p.comp fst)).eq (snd.comp fst))))

open Fast in
theorem fast : Fast matrix :=
  (fst.comp snd).table ((fst.comp (snd.comp fst)).table fast_cell)

theorem cell_spec (h : Represents a P B C) (D m : ℕ) (x y : ZMod p) :
    cell ((D,m),(p,a)) x.val y.val = true ↔
      y ∈ pad (reserved p D m a) (initial P B C) x := by
  have hx : chosen ((D,m),(p,a)) x.val = true ↔ x ∈ reserved p D m a := (mem_select _ _).symm
  by_cases e : x ∈ reserved p D m a
  · simp only [cell, hx.mpr e, ite_true, decide_eq_true_eq, ZMod.val_eq_zero,
      pad, ite_eq_left e, mem_singleton]
  · have ne := mt hx.mp e
    simp only [cell, ite_eq_right ne, some_field, Bool.and_eq_true, Local.base_spec h,
      value_spec, decide_eq_true_eq, ← ZMod.val_mul, (ZMod.val_injective p).eq_iff,
      pad, ite_eq_right e, mem_image]

theorem matrix_spec (h : Represents a P B C) (D m : ℕ) :
    matrix ((D,m),(p,a)) =
      Verifier.matrix (matrixOf (pad (reserved p D m a) (initial P B C))) := by
  unfold matrix Verifier.matrix
  congr 1
  funext x
  congr 1
  funext y
  rw [Bool.eq_iff_iff, matrixOf, decide_eq_true_eq]
  have e := cell_spec h D m (x.val : ZMod p) (y.val : ZMod p)
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at e

end Andreev.BitProgram.Pad
