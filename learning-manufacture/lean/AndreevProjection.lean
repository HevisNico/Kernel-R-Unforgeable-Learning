module

public import AndreevSwitch
public import AndreevTableau
public import AndreevRate

/-! # Literal projections for input-dependent lists

An entry is either constant, an external bit, or its negation. The choice
of the additional symbols uses a fixed enumeration of the prime field.
This also makes the filling identical on any two equal source rows with
the same allowed pool.
-/

@[expose] public section
namespace Andreev
open Polynomial Finset

variable {e p t : ℕ}

abbrev Projection (e p : ℕ) := ZMod p → ZMod p → Lit e

def Projection.eval (Y : Projection e p) (x : Bits e) : Matrix p :=
  fun a b => (Y a b).val false x

theorem Lit.factor (l : Lit e) (g : Bits e → Bool)
    (h : ∀ x y, l.val false x = l.val false y → g x = g y) :
    ∃ k : Lit e, ∀ x, k.val false x = g x := by
  by_cases yes : ∃ x, g x = true
  · obtain ⟨x, hx⟩ := yes
    by_cases no : ∃ y, g y = false
    · obtain ⟨y, hy⟩ := no
      have hxy : l.val false x ≠ l.val false y := by
        intro he
        have := h x y he
        simp [hx, hy] at this
      have dich : ∀ a b z : Bool, a ≠ b → z = a ∨ z = b := by decide
      refine ⟨if l.val false x then l else l.flip, fun z => ?_⟩
      rcases dich _ _ (l.val false z) hxy with he | he
      · rw [h z x he, hx]
        cases u : l.val false x <;> simp [he, u]
      · rw [h z y he, hy]
        cases u : l.val false x <;> cases v : l.val false y <;> simp_all
    · refine ⟨refLit.flip, fun z => ?_⟩
      have hn : g z ≠ false := fun hz => no ⟨z, hz⟩
      cases u : g z
      · exact (hn u).elim
      · rfl
  · refine ⟨refLit, fun z => ?_⟩
    have hn : g z ≠ true := fun hz => yes ⟨z, hz⟩
    cases u : g z
    · rfl
    · exact (hn u).elim

variable {α : Type} [DecidableEq α]

/-- Add the first missing symbols from the pool in a fixed order. -/
def fill (order : List α) (s pool : Finset α) (q : ℕ) : Finset α :=
  s ∪ (((order.filter fun a => decide (a ∈ pool \ s)).dedup).take (q - s.card)).toFinset

theorem fill_spec {order : List α} (cover : ∀ a, a ∈ order) {s pool : Finset α} {q : ℕ}
    (sub : s ⊆ pool) (lo : s.card ≤ q) (hi : q ≤ pool.card) :
    s ⊆ fill order s pool q ∧ fill order s pool q ⊆ pool ∧
      (fill order s pool q).card = q := by
  let xs := (order.filter fun a => decide (a ∈ pool \ s)).dedup
  have full : xs.toFinset = pool \ s := by
    ext a
    simp [xs, cover]
  have enough := List.toFinset_card_le xs
  rw [full, card_sdiff_of_subset sub] at enough
  let ys := xs.take (q - s.card)
  have hy : ys.toFinset ⊆ pool \ s := by
    rw [← full]
    exact fun _ ha => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha))
  have hd : Disjoint s ys.toFinset :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hy hb)).2 ha
  have distinct : ys.Nodup := (List.nodup_dedup _).sublist (List.take_sublist _ _)
  refine ⟨subset_union_left, union_subset sub (hy.trans sdiff_subset), ?_⟩
  change (s ∪ ys.toFinset).card = q
  rw [card_union_of_disjoint hd, List.toFinset_card_of_nodup distinct]
  unfold ys
  rw [List.length_take]
  omega

variable [Fact p.Prime] {A : Bits e → Rows (ZMod p)}

theorem RowLocal.project (h : RowLocal A) :
    ∃ Y : Projection e p, ∀ x, marked (Y.eval x) = A x := by
  choose l hl using h
  have entry (a b : ZMod p) :=
    (l a).factor (fun x => matrixOf (A x) a b) fun x y he => by
      unfold matrixOf
      rw [hl a x y he]
  choose Y hY using entry
  refine ⟨Y, fun x => ?_⟩
  have he : Projection.eval Y x = matrixOf (A x) :=
    funext fun a => funext fun b => hY a b x
  rw [he, marked_matrixOf]

theorem RowLocal.padded (h : RowLocal A) (Z : Finset (ZMod p)) :
    RowLocal (fun x => pad Z (A x)) := by
  intro a
  obtain ⟨l, hl⟩ := h a
  refine ⟨l, fun x y he => ?_⟩
  change pad Z (A x) a = pad Z (A y) a
  unfold pad
  rw [hl x y he]

/-- The two exceptional sets are chosen once for all inputs. The row
filler only consults the current row and its pool. -/
theorem RowLocal.equalize {P : (ZMod p)[X]} {S : Finset (ZMod p)} (h : RowLocal A)
    (h₂ : (2 : ZMod p) ≠ 0) (hm : Sq (-1 : ZMod p)) (bound : QuadraticBound (ZMod p))
    (size : (8 * (136 * t)) ^ 2 < Fintype.card (ZMod p)) (hd : P.natDegree < t)
    (hp : ¬ScalarSquare P) (hs : S.card ≤ t) (layout : ∀ x, Layout P (A x) S) :
    ∃ Y : Bits e → Rows (ZMod p), RowLocal Y ∧ ∀ x,
      (∀ a, (Y x a).card = quota (ZMod p)) ∧ Nonempty (Witness t (A x) ≃ Witness t (Y x)) := by
  obtain ⟨L, R, sl, sr, cover, hl, hr⟩ := balance (by omega) size hs (few_bad bound size hd hp)
  have large : 5 ≤ Fintype.card (ZMod p) := by have := degree_slack size; omega
  let Y : Bits e → Rows (ZMod p) := fun x a =>
    fill (Tableau.elems p) (A x a) (allowed P (A x) L R a) (quota (ZMod p))
  refine ⟨Y, ?_, fun x => ?_⟩
  · intro a
    obtain ⟨l, dep⟩ := h a
    refine ⟨l, fun x y he => ?_⟩
    have eq : allowed P (A x) L R a = allowed P (A y) L R a := by
      ext b
      simp only [allowed, mem_filter, dep x y he]
    simp only [Y, eq, dep x y he]
  · have spec (a : ZMod p) :
        A x a ⊆ Y x a ∧ Y x a ⊆ allowed P (A x) L R a ∧ (Y x a).card = quota (ZMod p) := by
      obtain ⟨sub, lo, hi⟩ := available h₂ hm large (layout x) sl sr cover a
      exact fill_spec Tableau.covers sub lo hi
    have same := meets_of_pool bound size hd hl hr (fun a => (spec a).1) (fun a => (spec a).2.1)
    exact ⟨fun a => (spec a).2.2, ⟨Equiv.subtypeEquivRight fun f =>
      and_congr_right fun hf => (same f hf).symm⟩⟩

end Andreev
