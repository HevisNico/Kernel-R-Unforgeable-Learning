module

public import AndreevBitSelect
public import AndreevBitRows

/-! # A canonical split of the deficient rows and the allowed pools -/

@[expose] public section
namespace Andreev.BitProgram.Local
open Finset
open Product (Data Entry Represents)

def half (d : Data) := count d.1 (fun i => minus (d,i)) / 2
def front (z : Input) := take (half z.1) (fun i => minus (z.1,i)) z.2
def leftFlag (z : Input) := marked z || front z
def rightFlag (z : Input) := marked z || (minus z && !front z)
def pool (z : Input) (y : ℕ) :=
  (!(both z y) || base z y) &&
    (leftFlag z || Symbols.isPower z.1.1 2 y) && (rightFlag z || right z y)

theorem fast_half : Fast half := (Fast.fst.count' fast_minus).div (.constNat 2)
theorem fast_front : Fast front := fast_half.take' fast_minus
theorem fast_left : Fast leftFlag := fast_marked.or fast_front
theorem fast_rightFlag : Fast rightFlag := fast_marked.or (fast_minus.and fast_front.neg)

theorem fast_pool : Fast (fun x : Input × ℕ => pool x.1 x.2) :=
  ((fast_both.imp fast_base).and ((fast_left.comp .fst).or
    ((Symbols.fast_power 2).comp ((fast_p.comp .fst).pair .snd)))).and
    ((fast_rightFlag.comp .fst).or fast_right)

variable {p t : ℕ} [Fact p.Prime] {a : List Entry} {P : Polynomial (ZMod p)}
    {B C : Finset (ZMod p)} (h : Represents a P B C)

def firstSet (p : ℕ) [NeZero p] (a : List Entry) :=
  select p fun i => front ((p,a),i)
def leftSet (p : ℕ) [NeZero p] (a : List Entry) :=
  select p fun i => leftFlag ((p,a),i)
def rightSet (p : ℕ) [NeZero p] (a : List Entry) :=
  select p fun i => rightFlag ((p,a),i)

include h

theorem first_spec :
    firstSet p a ⊆ bad P ∧ (firstSet p a).card = (bad P).card / 2 := by
  let f := fun i => minus ((p,a),i)
  have e : select p f = bad P := by
    ext x
    rw [mem_select]
    exact minus_spec h x
  have n : half (p,a) = (bad P).card / 2 := by
    rw [← e, select_count]
    rfl
  have H := select_take p (half (p,a)) f
  rw [e, n, min_eq_left (Nat.div_le_self _ _)] at H
  dsimp only [firstSet, front]
  rw [n]
  exact H

theorem left_spec : leftSet p a = special P B C ∪ firstSet p a := by
  ext x
  simp only [leftSet, firstSet, mem_union, mem_select, leftFlag, Bool.or_eq_true, marked_spec h]

theorem rightSet_spec : rightSet p a = special P B C ∪ (bad P \ firstSet p a) := by
  ext x
  simp only [rightSet, firstSet, mem_union, mem_sdiff, mem_select, rightFlag, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true, marked_spec h, minus_spec h]

theorem split_spec (pos : 1 ≤ t) (size : (8 * (136 * t)) ^ 2 < p)
    (hs : (special P B C).card ≤ t) (few : 16 * (bad P).card < 9 * p) :
    special P B C ⊆ leftSet p a ∧ special P B C ⊆ rightSet p a ∧
    bad P ⊆ leftSet p a ∪ rightSet p a ∧
    3 * (leftSet p a).card < p ∧ 3 * (rightSet p a).card < p := by
  rw [left_spec h, rightSet_spec h]
  refine ⟨subset_union_left, subset_union_left, ?_, ?_⟩
  · intro x hx
    by_cases hj : x ∈ firstSet p a
    · exact mem_union_left _ (mem_union_right _ hj)
    · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,hj⟩))
  obtain ⟨sub,card⟩ := first_spec h
  have := card_sdiff_add_card_eq_card sub
  have := card_union_le (special P B C) (firstSet p a)
  have := card_union_le (special P B C) (bad P \ firstSet p a)
  have slack := degree_slack (K := ZMod p) (t := t) (by rwa [ZMod.card])
  rw [ZMod.card] at slack
  omega

theorem pool_spec (x y : ZMod p) :
    pool ((p,a),x.val) y.val = true ↔
      y ∈ allowed P (initial P B C) (leftSet p a) (rightSet p a) x := by
  classical
  simp only [allowed, mem_filter]
  simp only [pool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    both_spec h, base_spec h, right_spec h, Symbols.power_spec, leftSet, rightSet, mem_select,
    mem_univ, true_and, imp_iff_not_or, not_not, Sq, and_assoc]

end Andreev.BitProgram.Local
