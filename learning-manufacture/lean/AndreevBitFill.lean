module

public import AndreevBitPools
public import AndreevBitVerifier

/-! # The deterministic equal-list matrix

Keep the initial entries. Add the first eligible unused entries in
each row up to the quota. Both the exceptional sets and the new symbols
are selected by the same prefix count.
-/

@[expose] public section
namespace Andreev.BitProgram.Local
open Finset
open Product (Data Entry Represents)

def extra (z : Input) (y : ℕ) := pool z y && !base z y
def missing (z : Input) := (z.1.1 + 3) / 4 - count z.1.1 (base z)
def fill (z : Input) (y : ℕ) := base z y || take (missing z) (extra z) y

def matrix (d : Data) : Verifier.Table :=
  List.ofFn fun x : Fin d.1 => List.ofFn fun y : Fin d.1 => fill (d,x.val) y.val

theorem fast_extra : Fast (fun x : Input × ℕ => extra x.1 x.2) :=
  fast_pool.and fast_base.neg

theorem fast_missing : Fast missing :=
  ((fast_p.add (.constNat 3)).div (.constNat 4)).sub (fast_p.count' fast_base)

theorem fast_fill : Fast (fun x : Input × ℕ => fill x.1 x.2) :=
  fast_base.or (fast_missing.take' fast_extra)

theorem fast : Fast matrix := Fast.fst.table (fast_p.table fast_fill)

variable {p t : ℕ} [Fact p.Prime] {a : List Entry} {P : Polynomial (ZMod p)}
    {B C : Finset (ZMod p)} (h : Represents a P B C)

def rows (p : ℕ) [NeZero p] (a : List Entry) : Rows (ZMod p) :=
  fun x => select p (fill ((p,a),x.val))

theorem matrix_spec : matrix (p,a) = Verifier.matrix (matrixOf (rows p a)) := by
  unfold matrix Verifier.matrix
  congr 1
  funext x
  congr 1
  funext y
  rw [Bool.eq_iff_iff]
  simp only [matrixOf, rows, decide_eq_true_eq, mem_select, ZMod.val_natCast,
    Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

include h

theorem row_spec (x : ZMod p)
    (ok : initial P B C x ⊆ allowed P (initial P B C) (leftSet p a) (rightSet p a) x ∧
      (initial P B C x).card ≤ quota (ZMod p) ∧ quota (ZMod p) ≤
        (allowed P (initial P B C) (leftSet p a) (rightSet p a) x).card) :
    initial P B C x ⊆ rows p a x ∧
    rows p a x ⊆ allowed P (initial P B C) (leftSet p a) (rightSet p a) x ∧
    (rows p a x).card = quota (ZMod p) := by
  let z : Input := ((p,a),x.val)
  let A := initial P B C x
  let U := allowed P (initial P B C) (leftSet p a) (rightSet p a) x
  let E := select p (take (missing z) (extra z))
  have sub : A ⊆ U := ok.1
  have baseEq : select p (base z) = A := by
    ext y
    rw [mem_select]
    exact base_spec h x y
  have extraEq : select p (extra z) = U \ A := by
    ext y
    rw [mem_select, mem_sdiff]
    simp only [extra, z, U, A, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      pool_spec h, base_spec h]
  have add : rows p a x = A ∪ E := by
    ext y
    simp only [rows, fill, mem_union, E, z, mem_select, Bool.or_eq_true, base_spec h]
    rfl
  have amount : missing z = quota (ZMod p) - A.card := by
    rw [← baseEq, select_count, quota, ZMod.card]
    rfl
  obtain ⟨le,num⟩ := select_take p (missing z) (extra z)
  rw [extraEq] at le num
  change E ⊆ U \ A at le
  have disj : Disjoint A E := disjoint_left.mpr fun _ hy he => (mem_sdiff.mp (le he)).2 hy
  rw [add, card_union_of_disjoint disj]
  refine ⟨subset_union_left, union_subset sub (le.trans sdiff_subset), ?_⟩
  have nums : E.card = min (missing z) (U \ A).card := num
  have lo : A.card ≤ quota (ZMod p) := ok.2.1
  have hi : quota (ZMod p) ≤ U.card := ok.2.2
  have := card_sdiff_add_card_eq_card sub
  omega

theorem equal (h₂ : (2 : ZMod p) ≠ 0) (hm : Sq (-1 : ZMod p)) (bound : QuadraticBound (ZMod p))
    (size : (8 * (136 * t)) ^ 2 < p) (hd : P.natDegree < t) (hp : ¬ScalarSquare P)
    (hs : (special P B C).card ≤ t) :
    Uniform p (rows p a) ∧ ∀ f : Polynomial (ZMod p), f.natDegree < t →
      (Meets (rows p a) f ↔ Meets (initial P B C) f) := by
  have large : (8 * (136 * t)) ^ 2 < Fintype.card (ZMod p) := by rwa [ZMod.card]
  have few := few_bad bound large hd hp
  rw [ZMod.card] at few
  obtain ⟨sl,sr,cover,hl,hr⟩ := split_spec h (by omega) size hs few
  have room : 5 ≤ Fintype.card (ZMod p) := by have := degree_slack large; omega
  have spec (x : ZMod p) := row_spec h x
    (available h₂ hm room (initial_layout h₂ hm P B C) sl sr
      (by intro y hy; simpa only [mem_union] using cover hy) x)
  refine ⟨fun x => by simpa [quota, ZMod.card] using (spec x).2.2, ?_⟩
  exact meets_of_pool (L := leftSet p a) (R := rightSet p a) bound large hd
    (by rwa [ZMod.card]) (by rwa [ZMod.card]) (fun x => (spec x).1) (fun x => (spec x).2.1)

end Andreev.BitProgram.Local
