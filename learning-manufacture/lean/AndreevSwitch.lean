module

public import AndreevPins
public import AndreevRows

/-! # Switching a single clause test per external bit

Each clause has its own field address. At that address we can require
the observed ternary test to have either truth value. The product,
the binary controls and the set of special rows stay fixed.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {e n v D : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K]
  {F : List (Triple v)}

/-- At any given field position the whole row depends on at most one
external bit. A reference literal represents a constant row. -/
def RowLocal (A : Bits e → Rows K) : Prop :=
  ∀ a, ∃ l : Lit e, ∀ x y, l.val false x = l.val false y → A x a = A y a

/-- This table records the logical clauses after switching. Only the
sums on constant blocks are used after the binary tests. -/
def Table.relabel (T : Table F D) (G : List (Triple v)) : Table G D where
  L := T.L
  B := T.B
  rootBit := T.rootBit
  trit j i l := if l = 0 then (G.get j).coeff i else 0

theorem Table.relabel_ranks (T : Table F D) (r : T.Ranks) (G : List (Triple v)) :
    (T.relabel G).Ranks := by
  refine ⟨r.span, r.rotations, r.basis, ?_⟩
  intro j i
  simp [relabel]

namespace LocalData
variable (o : LocalData F D K) (l : Fin F.length → Lit e)

def switched (x : Bits e) : Rows K := fun a =>
  (initial o.d.poly o.B ∅ a).filter fun y =>
    ∀ j, o.address j = a → (observed Clause (o.d.poly.eval a) y ↔ (l j).val false x = true)

theorem local_rows : RowLocal (o.switched l) := by
  intro a
  by_cases hit : ∃ j, o.address j = a
  · obtain ⟨j, rfl⟩ := hit
    refine ⟨l j, ?_⟩
    intro x y he
    unfold switched
    apply filter_congr
    intro z _
    apply forall_congr'
    intro k
    exact imp_congr_right fun hk => by rw [o.distinct hk, he]
  · refine ⟨refLit, ?_⟩
    intro x y _
    have miss : ∀ j, o.address j ≠ a := fun j h => hit ⟨j, h⟩
    simp [switched, miss]

variable (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K))
include h₂ hm

theorem switched_layout (x : Bits e) :
    Layout o.d.poly (o.switched l x) (special o.d.poly o.B o.C) := by
  have base := initial_layout h₂ hm o.d.poly o.B ∅
  have sub (a : K) : o.switched l x a ⊆ initial o.d.poly o.B ∅ a := filter_subset _ _
  refine ⟨fun a => (sub a).trans (base.tests a), ?_, ?_⟩
  · intro a _
    apply (card_le_card (sub a)).trans
    by_cases h : a ∈ special o.d.poly o.B ∅
    · exact base.special a h
    obtain ⟨hn, he⟩ := base.ordinary a h
    rw [he, quota]
    have count := simultaneous_count h₂ hm hn
    have := Fintype.card_pos (α := K)
    split at count <;> omega
  · intro a ha
    have hc : a ∉ o.C := fun h => ha (mem_insert_of_mem (mem_union_right _ h))
    have no : ∀ j, o.address j ≠ a := by
      intro j hj
      apply hc
      rw [o.addresses, ← hj]
      exact mem_image_of_mem _ (mem_univ _)
    have h : a ∉ special o.d.poly o.B ∅ := by simpa [special, hc] using ha
    obtain ⟨hn, he⟩ := base.ordinary a h
    exact ⟨hn, by simp only [switched, no, false_implies, implies_true, filter_true, he]⟩

theorem switched_pair (x : Bits e) (q : Pair o.d.poly) :
    Meets (o.switched l x) q.graph ↔
      checkOn q o.B Control ∧ checkOn q (zeros o.d.poly) Root ∧
        ∀ j, Clause (q.u.eval (o.address j)) (q.v.eval (o.address j)) ↔
          (l j).val false x = true := by
  have he (a : K) :
      observed Clause (o.d.poly.eval a) (q.graph.eval a) ↔ Clause (q.u.eval a) (q.v.eval a) := by
    have prod : o.d.poly.eval a = q.u.eval a * q.v.eval a := by rw [← eval_mul, q.prod]
    rw [prod, symbol_eval, observe_clause h₂]
  have base := initial_iff h₂ hm o.B ∅ q
  constructor
  · intro pass
    have sub : Meets (initial o.d.poly o.B ∅) q.graph :=
      fun a => (mem_filter.mp (pass a)).1
    obtain ⟨ctrl, root, _⟩ := base.mp sub
    exact ⟨ctrl, root, fun j => (he _).symm.trans ((mem_filter.mp (pass _)).2 j rfl)⟩
  · rintro ⟨ctrl, root, test⟩ a
    refine mem_filter.mpr ⟨base.mpr ⟨ctrl, root, by simp [checkOn]⟩ a, ?_⟩
    rintro j rfl
    exact (he _).trans (test j)

theorem switched_tests (x : Bits e) (G : List (Triple v))
    (ok : ∀ r y, (∀ j, (F.get j).Pass r y ↔ (l j).val false x = true) ↔ Holds G r y)
    (z : Copies v D) (s : Vector v) :
    Meets (o.switched l x) (o.d.pair z s).graph ↔ (o.T.relabel G).Tests z s := by
  rw [o.switched_pair l h₂ hm, o.binary, Table.Tests]
  apply and_congr_right
  intro ctrl
  have eq := o.T.agreement o.ranks ctrl
  rw [eq, o.roots, Table.clauses_iff _ (o.T.relabel_ranks o.ranks G), ← ok]
  refine and_congr Iff.rfl (forall_congr' ?_)
  intro j
  refine iff_congr ?_ Iff.rfl
  refine (o.atClause (first z) s j).trans ?_
  rw [← Triple.dot_iff (F.get j) (first z)]
  simp only [Table.ratio, repeatBits, ← sum_mul, o.ranks.program]

def realize_switched (x : Bits e) (G : List (Triple v))
    (ok : ∀ r y, (∀ j, (F.get j).Pass r y ↔ (l j).val false x = true) ↔ Holds G r y) :
    Realization G D K where
  family := o.d
  T := o.T.relabel G
  A := o.switched l x
  S := special o.d.poly o.B o.C
  small := o.d.special_count (NeZero.pos D) o.controls o.clauses
  layout := o.switched_layout l h₂ hm x
  anchor := fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.1 rfl
  reject := fun i h => o.d.rejects_zero h₂ o.B ∅ i (mem_filter.mp h).1
  ranks := o.T.relabel_ranks o.ranks G
  rows := o.switched_tests l h₂ hm x G ok

end LocalData
end Andreev
