module

public import AndreevLocal
public import AndreevProduct

/-! # Constructing the original rows from the factor family

Only field elements, the value of the product and the kind of row
enter the local predicates. The row construction has no access to a
solution of the circuit or to a global polynomial factorization.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {P : K[X]} {v D : ℕ}

def special (P : K[X]) (B C : Finset K) := insert 0 (zeros P ∪ B ∪ C)

def initial (P : K[X]) (B C : Finset K) : Rows K := fun x =>
  (simultaneous (P.eval x)).filter fun y =>
    (x = 0 → y = 0) ∧ (P.eval x = 0 → y ∈ rootSymbols K) ∧
    (x ∈ B → observed Control (P.eval x) y) ∧ (x ∈ C → observed Clause (P.eval x) y)

theorem initial_layout (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K)) (P : K[X]) (B C : Finset K) :
    Layout P (initial P B C) (special P B C) := by
  refine ⟨fun _ => filter_subset _ _, ?_, ?_⟩
  · intro x _
    unfold quota
    by_cases hz : P.eval x = 0
    · have sub : initial P B C x ⊆ rootSymbols K := fun _ h => (mem_filter.mp h).2.2.1 hz
      have := root_count h₂ hm
      exact le_trans (card_le_card sub) (by omega)
    have sub : initial P B C x ⊆ simultaneous (P.eval x) := filter_subset _ _
    have h := simultaneous_count h₂ hm hz
    have := Fintype.card_pos (α := K)
    exact le_trans (card_le_card sub) (by split at h <;> omega)
  · intro x hx
    simp only [special, zeros, mem_insert, mem_union, mem_filter, mem_univ, true_and,
      not_or] at hx
    exact ⟨hx.2.1.1, by simp [initial, hx.1, hx.2.1.1, hx.2.1.2, hx.2.2]⟩

def checkOn (q : Pair P) (B : Finset K) (test : K → K → Prop) : Prop :=
  ∀ x ∈ B, test (q.u.eval x) (q.v.eval x)

def Root (u v : K) := (u = 0 ∧ v ≠ 0 ∧ Sq v) ∨ (v = 0 ∧ u ≠ 0 ∧ Sq u)

theorem initial_iff (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K)) (B C : Finset K) (q : Pair P) :
    Meets (initial P B C) q.graph ↔
      checkOn q B Control ∧ checkOn q (zeros P) Root ∧ checkOn q C Clause := by
  have prod (x : K) : P.eval x = q.u.eval x * q.v.eval x := by rw [← eval_mul, q.prod]
  constructor
  · intro pass
    have h (x : K) := (mem_filter.mp (pass x)).2
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have he := (h x).2.2.1 hx
      rw [prod, symbol_eval] at he
      exact (observe_control h₂ hm).mp he
    · have hz := (mem_filter.mp hx).2
      have he := (h x).2.1 hz
      rw [symbol_eval] at he
      exact (root_iff h₂ hm ((prod x).symm.trans hz)).mp he
    · have he := (h x).2.2.2 hx
      rw [prod, symbol_eval] at he
      exact (observe_clause h₂).mp he
  · rintro ⟨hc, hr, ht⟩ x
    refine mem_filter.mpr ⟨mem_simultaneous.mpr (q.tests h₂ x), ?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact q.anchor
    · intro hz
      rw [symbol_eval]
      exact (root_iff h₂ hm ((prod x).symm.trans hz)).mpr
        (hr x (mem_filter.mpr ⟨mem_univ _, hz⟩))
    · intro hx
      rw [prod, symbol_eval]
      exact (observe_control h₂ hm).mpr (hc x hx)
    · intro hx
      rw [prod, symbol_eval]
      exact (observe_clause h₂).mpr (ht x hx)

namespace Family
variable (d : Family v D K)

theorem all_roots : zeros d.poly = univ.image d.a := by
  ext x
  simp only [zeros, mem_filter, mem_univ, true_and, poly, eval_prod, prod_eq_zero_iff, mem_image]
  constructor
  · rintro ⟨i | j, he⟩
    · have hn : d.e i ≠ 0 := by have := Nat.odd_iff.mp (d.odd i); omega
      simp [factor, base, exponent, line, pow_eq_zero_iff hn, d.nonzero i, sub_eq_zero] at he
      exact ⟨i, he.symm⟩
    · simp [factor, base, exponent, d.aux_nonzero] at he
  · rintro ⟨i, rfl⟩
    exact ⟨.inl i, (d.root_iff i _).mpr rfl⟩

theorem special_count {B C : Finset K} (hd : 1 ≤ D)
    (hb : B.card ≤ (v + 1) * D) (hc : C.card ≤ D) :
    (special d.poly B C).card ≤ 4 * (v+1) * D := by
  have hz : (zeros d.poly).card = (v+1) * D := by
    rw [d.all_roots, card_image_of_injective _ d.distinct, card_univ]
    simp [Slot, Var]
  have h := card_union_le (zeros d.poly) B
  have h' := card_union_le (zeros d.poly ∪ B) C
  have h'' := card_insert_le 0 (zeros d.poly ∪ B ∪ C)
  have : D ≤ (v+1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos v)
  unfold special
  rw [mul_assoc]
  omega

theorem rejects_zero (h₂ : (2 : K) ≠ 0) (B C : Finset K) (i : Slot v D) :
    0 ∉ initial d.poly B C (d.a i) := by
  have hz : d.a i ∈ zeros d.poly := by rw [d.all_roots]; exact mem_image_of_mem _ (mem_univ i)
  intro h
  exact no_zero_root h₂ ((mem_filter.mp h).2.2.1 (mem_filter.mp hz).2)

end Family

variable [NeZero D] {F : List (Triple v)}

/-- Local evaluation identities to be realized by the orbit search.
Only controls must be checked on arbitrary copies. On the other rows
the block-constant assignments suffice. -/
structure LocalData (F : List (Triple v)) (D : ℕ) [NeZero D] (K : Type)
    [Field K] [Fintype K] where
  d : Family v D K
  T : Table F D
  B : Finset K
  C : Finset K
  controls : B.card ≤ (v + 1) * D
  clauses : C.card ≤ D
  ranks : T.Ranks
  binary : ∀ z s, checkOn (d.pair z s) B Control ↔ T.Controls z s
  roots : ∀ b s, checkOn (d.pair (repeatBits b) s) (zeros d.poly) Root ↔
    ∀ i, T.matrix s (.inl i) = T.root b i
  address : Fin F.length → K
  distinct : Function.Injective address
  addresses : C = univ.image address
  atClause : ∀ b s j, let q := d.pair (repeatBits b) s
    Clause (q.u.eval (address j)) (q.v.eval (address j)) ↔ T.ratio j (repeatBits b) ≠ 0

theorem LocalData.ternary (o : LocalData F D K) (b : Choice v) (s : Vector v) :
    checkOn (o.d.pair (repeatBits b) s) o.C Clause ↔ o.T.Clauses (repeatBits b) := by
  rw [o.addresses]
  simp only [checkOn, mem_image, mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, Table.Clauses]
  exact forall_congr' (o.atClause b s)

def LocalData.realize (o : LocalData F D K) (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K)) :
    Realization F D K where
  family := o.d
  T := o.T
  A := initial o.d.poly o.B o.C
  S := special o.d.poly o.B o.C
  small := o.d.special_count (NeZero.pos D) o.controls o.clauses
  layout := initial_layout h₂ hm _ _ _
  anchor := fun _ h => (mem_filter.mp h).2.1 rfl
  reject := o.d.rejects_zero h₂ o.B o.C
  ranks := o.ranks
  rows := by
    intro z s
    rw [initial_iff h₂ hm, o.binary, Table.Tests]
    apply and_congr_right
    intro hc
    have e := o.T.agreement o.ranks hc
    conv_lhs => rw [e, o.roots, o.ternary]
    rw [← e]

end Andreev
