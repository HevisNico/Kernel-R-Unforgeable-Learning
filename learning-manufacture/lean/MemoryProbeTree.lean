import MemoryProbeLift
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Growing a tree inside an oriented probe

A tree records its vertex set as well as its directed edges. A new edge can
point either way. The same growth argument works when a vertex is forbidden
and when a partial hidden assignment must be extended along the tree.
-/

namespace MemoryProbe

open Finset

variable {V : Type} [DecidableEq V]

/-- Add one new vertex on a single edge of the probe. -/
inductive Tree (E : Finset (V × V)) : Finset V → Finset (V × V) → Prop
  | root (i : V) : Tree E {i} ∅
  | attach {s t a b e} : Tree E s t → a ∈ s → b ∉ s → e ∈ E →
      (e = (a, b) ∨ e = (b, a)) → Tree E (insert b s) (insert e t)

variable {E t : Finset (V × V)} {s : Finset V}

theorem Tree.subset (h : Tree E s t) : t ⊆ E := by
  induction h with
  | root => exact empty_subset _
  | attach _ _ _ he _ ih => exact insert_subset he ih

theorem Tree.ends (h : Tree E s t) :
    ∀ e ∈ t, e.1 ∈ s ∧ e.2 ∈ s := by
  induction h with
  | root => simp
  | @attach s t a b e _ ha _ _ dir ih =>
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · rcases dir with rfl | rfl <;> simp [ha]
    exact ⟨mem_insert_of_mem (ih d hd).1, mem_insert_of_mem (ih d hd).2⟩

theorem Tree.fresh {a b : V} {e : V × V} (h : Tree E s t) (hb : b ∉ s)
    (dir : e = (a, b) ∨ e = (b, a)) : e ∉ t := by
  intro he
  rcases dir with rfl | rfl
  · exact hb (h.ends _ he).2
  exact hb (h.ends _ he).1

theorem Tree.card (h : Tree E s t) : t.card + 1 = s.card := by
  induction h with
  | root => simp
  | attach h _ hb _ dir ih =>
    rw [card_insert_of_notMem (h.fresh hb dir), card_insert_of_notMem hb, ih]

theorem Tree.propagate (h : Tree E s t) (P : V → Prop)
    (step : ∀ a b, (a, b) ∈ t → (P a ↔ P b)) :
    ∀ a ∈ s, ∀ b ∈ s, P a ↔ P b := by
  induction h with
  | root => simp
  | @attach s t a b e _ ha _ _ dir ih =>
    have old := ih (fun i j hij => step i j (mem_insert_of_mem hij))
    have edge : P a ↔ P b := by
      rcases dir with rfl | rfl
      · exact step _ _ (mem_insert_self _ _)
      exact (step _ _ (mem_insert_self _ _)).symm
    have all (i) (hi : i ∈ insert b s) : P a ↔ P i := by
      rcases mem_insert.mp hi with rfl | hi
      · exact edge
      exact old a ha i hi
    exact fun i hi j hj => (all i hi).symm.trans (all j hj)

variable [Fintype V]

/-- Extend an invariant to a union of connected components. -/
theorem grow (E : Finset (V × V)) (P : Finset V → Prop)
    (start : ∃ s, P s)
    (step : ∀ s, P s → ∀ a ∈ s, ∀ b ∉ s, ∀ e ∈ E,
      e = (a, b) ∨ e = (b, a) → P (insert b s)) :
    ∃ s, P s ∧ ∀ a b, (a, b) ∈ E → (a ∈ s ↔ b ∈ s) := by
  classical
  obtain ⟨s₀, h₀⟩ := start
  obtain ⟨s, hs, maxs⟩ := exists_max_image (univ.filter P) card
    ⟨s₀, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
  have ps := (mem_filter.mp hs).2
  have closed (a b) (ha : a ∈ s) (e) (he : e ∈ E) (d : e = (a,b) ∨ e = (b,a)) :
      b ∈ s := by
    by_contra hb
    have h := maxs _ (mem_filter.mpr ⟨mem_univ _, step s ps a ha b hb e he d⟩)
    rw [card_insert_of_notMem hb] at h
    exact Nat.not_succ_le_self _ h
  exact ⟨s, ps, fun a b he =>
    ⟨fun ha => closed a b ha _ he (.inl rfl), fun hb => closed b a hb _ he (.inr rfl)⟩⟩

/-- A seed can be grown to the entire connected probe. -/
theorem span_of_grow (E : Finset (V × V)) (conn : Connected fun i j => (i,j) ∈ E)
    (P : Finset V → Prop) (i : V) (start : ∃ s, i ∈ s ∧ P s)
    (step : ∀ s, P s → ∀ a ∈ s, ∀ b ∉ s, ∀ e ∈ E,
      e = (a, b) ∨ e = (b, a) → P (insert b s)) : P univ := by
  obtain ⟨s, ⟨hi, ps⟩, closed⟩ :=
    grow E (fun s => i ∈ s ∧ P s) start fun s hs a ha b hb e he d =>
      ⟨mem_insert_of_mem hs.1, step s hs.2 a ha b hb e he d⟩
  have hu : s = univ := eq_univ_of_forall (fun j => conn (· ∈ s) closed i j hi)
  exact hu ▸ ps

theorem spanning_tree (E : Finset (V × V)) (conn : Connected fun i j => (i,j) ∈ E)
    (i : V) : ∃ t, Tree E univ t := by
  apply span_of_grow E conn (fun s => ∃ t, Tree E s t) i
  · exact ⟨{i}, mem_singleton_self _, ∅, .root i⟩
  rintro s ⟨t, h⟩ a ha b hb e he d
  exact ⟨_, h.attach ha hb he d⟩

/-- Grow the component of the first endpoint after deleting the middle
vertex. It contains the other endpoint by the corner property. -/
theorem tree_away {i j k : V} (hi : i ≠ j)
    (path : ∀ f : V → Prop, (∀ a b, a ≠ j → b ≠ j → (a,b) ∈ E → (f a ↔ f b)) →
      f i → f k) : ∃ s t, Tree E s t ∧ i ∈ s ∧ k ∈ s ∧ j ∉ s := by
  let F := E.filter fun e => e.1 ≠ j ∧ e.2 ≠ j
  let P := fun s => i ∈ s ∧ j ∉ s ∧ ∃ t, Tree E s t
  have start : ∃ s, P s := ⟨{i}, mem_singleton_self _, by simpa using hi.symm, ∅, .root i⟩
  have step : ∀ s, P s → ∀ a ∈ s, ∀ b ∉ s, ∀ e ∈ F,
      e = (a, b) ∨ e = (b, a) → P (insert b s) := by
    rintro s ⟨his, hjs, t, ht⟩ a ha b hb e he d
    obtain ⟨he', h₁, h₂⟩ := mem_filter.mp he
    have hbj : b ≠ j := by rcases d with rfl | rfl; exact h₂; exact h₁
    exact ⟨mem_insert_of_mem his, by simp [hbj.symm, hjs], _, ht.attach ha hb he' d⟩
  obtain ⟨s, ⟨his, hjs, t, ht⟩, closed⟩ := grow F P start step
  exact ⟨s, t, ht, his, path (· ∈ s)
    (fun a b ha hb he => closed a b (mem_filter.mpr ⟨he, ha, hb⟩)) his, hjs⟩

end MemoryProbe
