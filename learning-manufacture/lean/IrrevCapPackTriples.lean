import IrrevPeelBall
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

/-!
# Packing a region with triples of diameter at most four

Paragraph "Packing the triples" of Lemma 4 in `capacity.tex` (PR 126): a finite graph whose
components have more than `K` vertices can be covered by disjoint triples, each inside the
radius-two ball of one of its vertices (so of diameter at most four), up to at most two vertices
per component, i.e. up to at most `2|S|/(K+1)` vertices.

The paper roots a spanning tree of each component and processes it from the leaves up. Here the
same recursion is run on the connected set itself: at a root `v` the components of `W \ {v}` are
the "children", each processed recursively from a neighbour `c` of `v`; each child passes up a
remainder `∅`, `{c}` or `{c, d}` with `d` adjacent to `c` (`RootRem`), and the remainders are
merged one component at a time into a pool of at most two unused sites within distance two of
`v`, one of them adjacent to `v` if the pool is nonempty (`PoolRem`). As in the paper, a pool of
size one is passed up together with `v`, a pool of size two forms a triple with `v`, and at most
two sites per component are lost.

* `IsPacking Γ W P`: `P` is a family of pairwise disjoint triples inside `W`, each contained in a
  radius-two ball `ball Γ 2 {x}`; `cover P` is their union and `#(cover P) = 3 * #P`.
* `exists_packing_rooted`: a set `W` connected (inside `W`) from `v ∈ W` has a packing leaving
  `∅`, `{v}` or `{v, c}` with `c` adjacent to `v` (`RootRem`).
* `exists_packing`: if every component of `Z` (inside `Z`) has more than `K` vertices, some
  packing of `Z` misses at most `2|Z|/(K+1)` vertices: `(K + 1) * #(Z \ cover P) ≤ 2 * #Z`.
-/

namespace Irrev
namespace Cap
namespace Pack

open Finset Irrev.Peel

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Restricting twice is restricting to the smaller set. -/
theorem restrict_restrict_of_subset {G : SimpleGraph V} {S W : Finset V} (h : W ⊆ S) :
    restrict (restrict G S) W = restrict G W := by
  ext u w
  simp only [restrict_adj]
  constructor
  · rintro ⟨⟨huw, -, -⟩, hu, hw⟩
    exact ⟨huw, hu, hw⟩
  · rintro ⟨huw, hu, hw⟩
    exact ⟨⟨huw, h hu, h hw⟩, hu, hw⟩

section Packing

variable (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- The set of sites covered by a family of triples. -/
def cover (P : Finset (Finset V)) : Finset V := P.biUnion id

/-- `P` is a packing of `W` by triples of small diameter: its members are pairwise disjoint sets
of three sites of `W`, each inside the radius-two ball (in `Γ`) of some vertex, hence of diameter
at most four (`IsPacking.diam_le_four`). -/
structure IsPacking (W : Finset V) (P : Finset (Finset V)) : Prop where
  card_eq : ∀ t ∈ P, #t = 3
  subset : ∀ t ∈ P, t ⊆ W
  near : ∀ t ∈ P, ∃ x, t ⊆ ball Γ 2 {x}
  disjoint : (P : Set (Finset V)).PairwiseDisjoint id

/-- What a connected set rooted at `v` passes up: at most two sites, inside `B_1(v)`, and
containing `v` when nonempty, i.e. `∅`, `{v}` or `{v, c}` with `c` adjacent to `v`. -/
def RootRem (v : V) (R : Finset V) : Prop :=
  #R ≤ 2 ∧ R ⊆ ball Γ 1 {v} ∧ (R.Nonempty → v ∈ R)

/-- The pool at `v` after merging some children: at most two unused sites within distance two
of `v`, one of them adjacent to `v` when the pool is nonempty. -/
def PoolRem (v : V) (X : Finset V) : Prop :=
  #X ≤ 2 ∧ X ⊆ ball Γ 2 {v} ∧ (X.Nonempty → ∃ n ∈ X, Γ.Adj v n)

variable {Γ}

omit [Fintype V] in
theorem mem_cover {P : Finset (Finset V)} {v : V} : v ∈ cover P ↔ ∃ t ∈ P, v ∈ t := by
  simp [cover]

omit [Fintype V] in
theorem cover_union (P₁ P₂ : Finset (Finset V)) : cover (P₁ ∪ P₂) = cover P₁ ∪ cover P₂ :=
  union_biUnion

omit [Fintype V] in
theorem cover_insert (t : Finset V) (P : Finset (Finset V)) :
    cover (insert t P) = t ∪ cover P :=
  biUnion_insert

theorem IsPacking.empty (W : Finset V) : IsPacking Γ W ∅ :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem IsPacking.cover_subset {W : Finset V} {P : Finset (Finset V)} (h : IsPacking Γ W P) :
    cover P ⊆ W := by
  intro v hv
  obtain ⟨t, ht, hvt⟩ := mem_cover.1 hv
  exact h.subset t ht hvt

/-- A packing by `m` triples covers exactly `3m` sites. -/
theorem IsPacking.card_cover {W : Finset V} {P : Finset (Finset V)} (h : IsPacking Γ W P) :
    #(cover P) = 3 * #P := by
  rw [cover, card_biUnion h.disjoint]
  simp only [id]
  rw [sum_congr rfl (fun t ht => h.card_eq t ht), sum_const, smul_eq_mul, mul_comm]

/-- Covered and uncovered sites of a packing of `W` add up to `|W|`. -/
theorem IsPacking.card_sdiff_add {W : Finset V} {P : Finset (Finset V)} (h : IsPacking Γ W P) :
    #(W \ cover P) + 3 * #P = #W := by
  rw [← h.card_cover, card_sdiff_add_card_eq_card h.cover_subset]

theorem IsPacking.mono {W W' : Finset V} {P : Finset (Finset V)} (h : IsPacking Γ W P)
    (hW : W ⊆ W') : IsPacking Γ W' P :=
  ⟨h.card_eq, fun t ht => (h.subset t ht).trans hW, h.near, h.disjoint⟩

/-- Every triple of a packing has diameter at most four. -/
theorem IsPacking.diam_le_four {W : Finset V} {P : Finset (Finset V)} (h : IsPacking Γ W P)
    {t : Finset V} (ht : t ∈ P) {x y : V} (hx : x ∈ t) (hy : y ∈ t) : y ∈ ball Γ 4 {x} := by
  obtain ⟨z, hz⟩ := h.near t ht
  have hzx : z ∈ ball Γ 2 {x} := mem_ball_singleton_comm.1 (hz hx)
  exact mem_ball_ball hzx (hz hy)

theorem IsPacking.union {W₁ W₂ : Finset V} {P₁ P₂ : Finset (Finset V)} (h₁ : IsPacking Γ W₁ P₁)
    (h₂ : IsPacking Γ W₂ P₂) (hd : Disjoint W₁ W₂) : IsPacking Γ (W₁ ∪ W₂) (P₁ ∪ P₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases mem_union.1 ht with ht | ht
    · exact h₁.card_eq t ht
    · exact h₂.card_eq t ht
  · intro t ht
    rcases mem_union.1 ht with ht | ht
    · exact (h₁.subset t ht).trans subset_union_left
    · exact (h₂.subset t ht).trans subset_union_right
  · intro t ht
    rcases mem_union.1 ht with ht | ht
    · exact h₁.near t ht
    · exact h₂.near t ht
  · rw [coe_union, Set.pairwiseDisjoint_union]
    refine ⟨h₁.disjoint, h₂.disjoint, fun t ht t' ht' _ => ?_⟩
    exact hd.mono (h₁.subset t ht) (h₂.subset t' ht')

theorem IsPacking.insert {W : Finset V} {P : Finset (Finset V)} (h : IsPacking Γ W P)
    {t : Finset V} (ht : #t = 3) (htW : t ⊆ W) (htd : Disjoint t (cover P))
    (hx : ∃ x, t ⊆ ball Γ 2 {x}) : IsPacking Γ W (insert t P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t' ht'
    rcases mem_insert.1 ht' with rfl | ht'
    · exact ht
    · exact h.card_eq t' ht'
  · intro t' ht'
    rcases mem_insert.1 ht' with rfl | ht'
    · exact htW
    · exact h.subset t' ht'
  · intro t' ht'
    rcases mem_insert.1 ht' with rfl | ht'
    · exact hx
    · exact h.near t' ht'
  · rw [coe_insert]
    refine h.disjoint.insert (fun t' ht' _ => ?_)
    exact htd.mono_right (fun v hv => mem_cover.2 ⟨t', ht', hv⟩)

omit [Fintype V] in
/-- The uncovered part of a union of packings of disjoint sets. -/
theorem sdiff_cover_union {W₁ W₂ : Finset V} {P₁ P₂ : Finset (Finset V)}
    (h₁ : cover P₁ ⊆ W₁) (h₂ : cover P₂ ⊆ W₂) (hd : Disjoint W₁ W₂) :
    (W₁ ∪ W₂) \ cover (P₁ ∪ P₂) = (W₁ \ cover P₁) ∪ (W₂ \ cover P₂) := by
  ext v
  simp only [cover_union, mem_sdiff, mem_union, not_or]
  constructor
  · rintro ⟨hv | hv, h1, h2⟩
    · exact Or.inl ⟨hv, h1⟩
    · exact Or.inr ⟨hv, h2⟩
  · rintro (⟨hv, h1⟩ | ⟨hv, h2⟩)
    · exact ⟨Or.inl hv, h1, fun h => disjoint_left.1 hd hv (h₂ h)⟩
    · exact ⟨Or.inr hv, fun h => disjoint_left.1 hd (h₁ h) hv, h2⟩

omit [Fintype V] in
theorem sdiff_cover_insert (W t : Finset V) (P : Finset (Finset V)) :
    W \ cover (insert t P) = (W \ cover P) \ t := by
  ext v
  simp only [cover_insert, mem_sdiff, mem_union]
  tauto

/-- **Closing a pool.** A pool of at most four sites within distance two of `v`, one adjacent to
`v` when nonempty, is reduced to at most two sites by forming one triple (keeping a neighbour of
`v` when four sites are present). -/
theorem exists_pool_of_le_four {U : Finset V} {P : Finset (Finset V)} (hP : IsPacking Γ U P)
    {v : V} (h4 : #(U \ cover P) ≤ 4) (hb : U \ cover P ⊆ ball Γ 2 {v})
    (hn : (U \ cover P).Nonempty → ∃ n ∈ U \ cover P, Γ.Adj v n) :
    ∃ P' : Finset (Finset V), IsPacking Γ U P' ∧ PoolRem Γ v (U \ cover P') := by
  set Y := U \ cover P with hY
  have hYU : Y ⊆ U := sdiff_subset
  have hYd : Disjoint Y (cover P) := sdiff_disjoint
  by_cases h2 : #Y ≤ 2
  · exact ⟨P, hP, h2, hb, hn⟩
  by_cases h3 : #Y = 3
  · refine ⟨insert Y P, hP.insert h3 hYU hYd ⟨v, hb⟩, ?_⟩
    rw [sdiff_cover_insert, ← hY, sdiff_self, bot_eq_empty]
    simp [PoolRem]
  have h4' : #Y = 4 := by omega
  obtain ⟨n, hnY, hvn⟩ := hn (card_pos.1 (by omega))
  have ht : #(Y.erase n) = 3 := by rw [card_erase_of_mem hnY, h4']
  refine ⟨insert (Y.erase n) P,
    hP.insert ht ((erase_subset n Y).trans hYU) (hYd.mono_left (erase_subset n Y))
      ⟨v, (erase_subset n Y).trans hb⟩, ?_⟩
  rw [sdiff_cover_insert, ← hY, sdiff_erase hnY, sdiff_self, bot_eq_empty, insert_empty_eq]
  refine ⟨by simp, singleton_subset_iff.2 (hb hnY), fun _ => ⟨n, mem_singleton_self n, hvn⟩⟩

/-- `c` adjacent to `v` lies in `B_1(v)`. -/
theorem mem_ball_one_of_adj {v c : V} (h : Γ.Adj v c) : c ∈ ball Γ 1 {v} := by
  rw [ball_one, mem_nbhd]
  exact Or.inr ⟨v, mem_singleton_self v, h⟩

/-- **Merging one child into the pool.** If `U` is the disjoint union of a child component `C`,
rooted at a neighbour `c` of `v`, and of a part `U'` already processed into a pool at `v`, then
`U` can be processed into a pool at `v`. -/
theorem merge_step {C U' : Finset V} (hd : Disjoint C U') {c v : V} (hvc : Γ.Adj v c)
    {PC P' : Finset (Finset V)} (hPC : IsPacking Γ C PC) (hRC : RootRem Γ c (C \ cover PC))
    (hP' : IsPacking Γ U' P') (hX : PoolRem Γ v (U' \ cover P')) :
    ∃ P : Finset (Finset V), IsPacking Γ (C ∪ U') P ∧ PoolRem Γ v ((C ∪ U') \ cover P) := by
  have hP := hPC.union hP' hd
  have hY := sdiff_cover_union hPC.cover_subset hP'.cover_subset hd
  obtain ⟨hRC2, hRCb, hRCv⟩ := hRC
  obtain ⟨hX2, hXb, hXn⟩ := hX
  apply exists_pool_of_le_four hP
  · rw [hY]
    exact (card_union_le _ _).trans (by omega)
  · rw [hY]
    refine union_subset (fun x hx => ?_) hXb
    exact mem_ball_ball (mem_ball_one_of_adj hvc) (hRCb hx)
  · rw [hY]
    intro hne
    by_cases hR : (C \ cover PC).Nonempty
    · exact ⟨c, mem_union_left _ (hRCv hR), hvc⟩
    · rw [not_nonempty_iff_eq_empty] at hR
      rw [hR, empty_union] at hne ⊢
      exact hXn hne

/-- **The root decision.** With the pool of `W \ {v}` at hand: an empty pool leaves `{v}`, a
pool `{n}` leaves `{v, n}`, and a pool of two sites forms a triple with `v`. -/
theorem root_step {W : Finset V} {v : V} (hv : v ∈ W) {P : Finset (Finset V)}
    (hP : IsPacking Γ (W.erase v) P) (hX : PoolRem Γ v (W.erase v \ cover P)) :
    ∃ P' : Finset (Finset V), IsPacking Γ W P' ∧ RootRem Γ v (W \ cover P') := by
  set Y := W.erase v \ cover P with hYdef
  obtain ⟨hY2, hYb, hYn⟩ := hX
  have hvP : v ∉ cover P := fun h => (mem_erase.1 (hP.cover_subset h)).1 rfl
  have hWY : W \ cover P = insert v Y := by
    ext x
    simp only [hYdef, mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨hx, hxP⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨⟨hxv, hx⟩, hxP⟩
    · rintro (rfl | ⟨⟨-, hx⟩, hxP⟩)
      · exact ⟨hv, hvP⟩
      · exact ⟨hx, hxP⟩
  have hvY : v ∉ Y := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
  have hPW : IsPacking Γ W P := hP.mono (erase_subset v W)
  have hvb : v ∈ ball Γ 1 {v} := subset_ball 1 {v} (mem_singleton_self v)
  by_cases h2 : #Y = 2
  · have ht : #(insert v Y) = 3 := by rw [card_insert_of_notMem hvY, h2]
    have htW : insert v Y ⊆ W := by
      rw [← hWY]; exact sdiff_subset
    have htd : Disjoint (insert v Y) (cover P) := by
      rw [← hWY]; exact sdiff_disjoint
    have htb : insert v Y ⊆ ball Γ 2 {v} :=
      insert_subset (subset_ball 2 {v} (mem_singleton_self v)) hYb
    refine ⟨insert (insert v Y) P, hPW.insert ht htW htd ⟨v, htb⟩, ?_⟩
    rw [sdiff_cover_insert, hWY, sdiff_self, bot_eq_empty]
    simp [RootRem]
  · refine ⟨P, hPW, ?_⟩
    rw [hWY]
    rcases Y.eq_empty_or_nonempty with hY0 | hYne
    · rw [hY0, insert_empty_eq]
      exact ⟨by simp, singleton_subset_iff.2 hvb, fun _ => mem_singleton_self v⟩
    · have h1 : #Y = 1 := by have := hYne.card_pos; omega
      obtain ⟨n, hnY, hvn⟩ := hYn hYne
      obtain ⟨m, hm⟩ := card_eq_one.1 h1
      rw [hm] at hnY ⊢
      rw [mem_singleton] at hnY
      subst hnY
      refine ⟨(card_insert_le _ _).trans (by simp), insert_subset hvb ?_,
        fun _ => mem_insert_self v _⟩
      exact singleton_subset_iff.2 (mem_ball_one_of_adj hvn)

end Packing

section Components

/-- `U` is a union of components of `Z`: no edge of `Γ` leaves `U` inside `Z`. -/
def Closed (Γ : SimpleGraph V) (Z U : Finset V) : Prop := ∀ x ∈ U, ∀ y ∈ Z, Γ.Adj x y → y ∈ U

omit [Fintype V] [DecidableEq V] in
theorem closed_self (Γ : SimpleGraph V) (Z : Finset V) : Closed Γ Z Z := fun _ _ _ hy _ => hy

omit [Fintype V] [DecidableEq V] in
theorem mem_of_reachable_of_closed {Γ : SimpleGraph V} {Z U : Finset V} (hc : Closed Γ Z U)
    {x y : V} (hx : x ∈ U) (h : (restrict Γ Z).Reachable x y) : y ∈ U := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hyz ih => exact hc _ ih _ hyz.2.2 hyz.1

variable (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- The connected component of `x` inside `Z`: the sites reachable from `x` by walks in `Z`. -/
def comp (Z : Finset V) (x : V) : Finset V := Z.filter ((restrict Γ Z).Reachable x)

variable {Γ}

theorem comp_subset_self (Z : Finset V) (x : V) : comp Γ Z x ⊆ Z := filter_subset _ _

theorem mem_comp {Z : Finset V} {x y : V} :
    y ∈ comp Γ Z x ↔ y ∈ Z ∧ (restrict Γ Z).Reachable x y := mem_filter

theorem mem_comp_self {Z : Finset V} {x : V} (hx : x ∈ Z) : x ∈ comp Γ Z x :=
  mem_comp.2 ⟨hx, SimpleGraph.Reachable.refl x⟩

theorem comp_subset {Z U : Finset V} (hc : Closed Γ Z U) {x : V} (hx : x ∈ U) :
    comp Γ Z x ⊆ U :=
  fun _ hy => mem_of_reachable_of_closed hc hx (mem_comp.1 hy).2

theorem closed_sdiff_comp {Z U : Finset V} (hU : U ⊆ Z) (hc : Closed Γ Z U) (x : V) :
    Closed Γ Z (U \ comp Γ Z x) := by
  intro y hy z hz hyz
  rw [mem_sdiff] at hy ⊢
  refine ⟨hc y hy.1 z hz hyz, fun hzC => hy.2 ?_⟩
  rw [mem_comp] at hzC ⊢
  exact ⟨hU hy.1, hzC.2.trans (SimpleGraph.Adj.reachable ⟨hyz.symm, hz, hU hy.1⟩)⟩

/-- A component is connected inside itself. -/
theorem reachable_comp {Z : Finset V} {x y : V} (h : (restrict Γ Z).Reachable x y) :
    (restrict Γ (comp Γ Z x)).Reachable x y := by
  have h' := h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h'
  induction h' with
  | refl => exact SimpleGraph.Reachable.refl x
  | @tail b c hab hbc ih =>
    have hxb : (restrict Γ Z).Reachable x b := (SimpleGraph.reachable_iff_reflTransGen _ _).2 hab
    have hb : b ∈ comp Γ Z x := mem_comp.2 ⟨hbc.2.1, hxb⟩
    have hc : c ∈ comp Γ Z x := mem_comp.2 ⟨hbc.2.2, hxb.trans hbc.reachable⟩
    exact (ih hxb).trans (SimpleGraph.Adj.reachable ⟨hbc.1, hb, hc⟩)

omit [Fintype V] [DecidableRel Γ.Adj] in
/-- A site `x ≠ v` joined to `v` inside `W` is joined inside `W \ {v}` to a neighbour of `v`. -/
theorem exists_adj_of_reachable {W : Finset V} {v x : V} (h : (restrict Γ W).Reachable x v)
    (hxv : x ≠ v) :
    ∃ c ∈ W.erase v, (restrict Γ (W.erase v)).Reachable x c ∧ Γ.Adj c v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hxv
  | @head x y hxy _ ih =>
    by_cases hy : y = v
    · subst hy
      exact ⟨x, mem_erase.2 ⟨hxv, hxy.2.1⟩, SimpleGraph.Reachable.refl x, hxy.1⟩
    · obtain ⟨c, hc, hyc, hcv⟩ := ih hy
      have hadj : (restrict Γ (W.erase v)).Adj x y :=
        ⟨hxy.1, mem_erase.2 ⟨hxv, hxy.2.1⟩, mem_erase.2 ⟨hy, hxy.2.2⟩⟩
      exact ⟨c, hc, hadj.reachable.trans hyc, hcv⟩

end Components

section Main

variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- **Processing the children of `v` one component at a time.** Given the recursion for all
proper subsets of `W`, every union `U` of components of `W \ {v}` can be packed up to a pool at
`v` (`PoolRem`). -/
theorem exists_pool {W : Finset V} {v : V} (hv : v ∈ W)
    (hconn : ∀ y ∈ W, (restrict Γ W).Reachable v y)
    (ih : ∀ C ⊂ W, ∀ c ∈ C, (∀ y ∈ C, (restrict Γ C).Reachable c y) →
      ∃ P : Finset (Finset V), IsPacking Γ C P ∧ RootRem Γ c (C \ cover P)) :
    ∀ U : Finset V, U ⊆ W.erase v → Closed Γ (W.erase v) U →
      ∃ P : Finset (Finset V), IsPacking Γ U P ∧ PoolRem Γ v (U \ cover P) := by
  intro U
  induction U using Finset.strongInduction with
  | H U ihU =>
    intro hU hcl
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, IsPacking.empty _, by simp [PoolRem]⟩
    set C := comp Γ (W.erase v) x with hCdef
    have hCU : C ⊆ U := comp_subset hcl hx
    have hxC : x ∈ C := mem_comp_self (hU hx)
    have hxW : x ∈ W := (mem_erase.1 (hU hx)).2
    have hxv : x ≠ v := (mem_erase.1 (hU hx)).1
    obtain ⟨c, hcZ, hxc, hcv⟩ := exists_adj_of_reachable (hconn x hxW).symm hxv
    have hcC : c ∈ C := mem_comp.2 ⟨hcZ, hxc⟩
    have hCconn : ∀ y ∈ C, (restrict Γ C).Reachable c y := fun y hy =>
      (reachable_comp hxc).symm.trans (reachable_comp (mem_comp.1 hy).2)
    have hCW : C ⊂ W := (hCU.trans hU).trans_ssubset (erase_ssubset hv)
    obtain ⟨PC, hPC, hRC⟩ := ih C hCW c hcC hCconn
    obtain ⟨P', hP', hX⟩ := ihU (U \ C) (sdiff_ssubset hCU ⟨x, hxC⟩)
      (sdiff_subset.trans hU) (closed_sdiff_comp hU hcl x)
    have h := merge_step disjoint_sdiff hcv.symm hPC hRC hP' hX
    rwa [union_sdiff_of_subset hCU] at h

/-- **Packing a connected set.** If every site of `W` is joined to `v ∈ W` inside `W`, then `W`
has a packing by triples of diameter at most four leaving `∅`, `{v}` or `{v, c}` with `c`
adjacent to `v`. -/
theorem exists_packing_rooted (W : Finset V) :
    ∀ v ∈ W, (∀ y ∈ W, (restrict Γ W).Reachable v y) →
      ∃ P : Finset (Finset V), IsPacking Γ W P ∧ RootRem Γ v (W \ cover P) := by
  induction W using Finset.strongInduction with
  | H W ih =>
    intro v hv hconn
    obtain ⟨P, hP, hX⟩ := exists_pool hv hconn ih (W.erase v) subset_rfl (closed_self _ _)
    exact root_step hv hP hX

/-- A packing of a connected set loses at most two sites. -/
theorem exists_packing_connected {W : Finset V} {v : V} (hv : v ∈ W)
    (hconn : ∀ y ∈ W, (restrict Γ W).Reachable v y) :
    ∃ P : Finset (Finset V), IsPacking Γ W P ∧ #(W \ cover P) ≤ 2 := by
  obtain ⟨P, hP, hR⟩ := exists_packing_rooted W v hv hconn
  exact ⟨P, hP, hR.1⟩

/-- Packing a union of components, each with more than `K` sites, loses at most `2/(K+1)` of
its sites. -/
theorem exists_packing_closed {Z : Finset V} {K : ℕ} (hcomp : ∀ x ∈ Z, K < #(comp Γ Z x)) :
    ∀ U : Finset V, U ⊆ Z → Closed Γ Z U →
      ∃ P : Finset (Finset V), IsPacking Γ U P ∧ (K + 1) * #(U \ cover P) ≤ 2 * #U := by
  intro U
  induction U using Finset.strongInduction with
  | H U ihU =>
    intro hU hcl
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, IsPacking.empty _, by simp⟩
    set C := comp Γ Z x with hCdef
    have hCU : C ⊆ U := comp_subset hcl hx
    have hxC : x ∈ C := mem_comp_self (hU hx)
    have hCconn : ∀ y ∈ C, (restrict Γ C).Reachable x y :=
      fun y hy => reachable_comp (mem_comp.1 hy).2
    obtain ⟨PC, hPC, hRC⟩ := exists_packing_connected hxC hCconn
    obtain ⟨P', hP', hR'⟩ := ihU (U \ C) (sdiff_ssubset hCU ⟨x, hxC⟩)
      (sdiff_subset.trans hU) (closed_sdiff_comp hU hcl x)
    have hd : Disjoint C (U \ C) := disjoint_sdiff
    have hP := hPC.union hP' hd
    have hY := sdiff_cover_union hPC.cover_subset hP'.cover_subset hd
    rw [union_sdiff_of_subset hCU] at hP hY
    refine ⟨PC ∪ P', hP, ?_⟩
    have hKC : K + 1 ≤ #C := hcomp x (hU hx)
    have hcardU : #U = #C + #(U \ C) := by rw [add_comm, card_sdiff_add_card_eq_card hCU]
    have hle : #(U \ cover (PC ∪ P')) ≤ #(C \ cover PC) + #((U \ C) \ cover P') := by
      rw [hY]; exact card_union_le _ _
    calc (K + 1) * #(U \ cover (PC ∪ P'))
        ≤ (K + 1) * #(C \ cover PC) + (K + 1) * #((U \ C) \ cover P') := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ hle
      _ ≤ (K + 1) * 2 + 2 * #(U \ C) := by gcongr
      _ ≤ 2 * #C + 2 * #(U \ C) := by omega
      _ = 2 * #U := by rw [hcardU, mul_add]

/-- **Packing the triples** (`capacity.tex`, Lemma 4). If every component of `Z` (inside `Z`)
has more than `K` sites, `Z` has a packing by `m` disjoint triples, each in a radius-two ball,
with `(K + 1)(|Z| - 3m) ≤ 2|Z|`: at most two sites are lost per component. -/
theorem exists_packing {Z : Finset V} {K : ℕ} (hcomp : ∀ x ∈ Z, K < #(comp Γ Z x)) :
    ∃ P : Finset (Finset V), IsPacking Γ Z P ∧ (K + 1) * #(Z \ cover P) ≤ 2 * #Z := by
  obtain ⟨P, hP, h⟩ := exists_packing_closed hcomp Z subset_rfl (closed_self Γ Z)
  exact ⟨P, hP, h⟩

/-- The packing bound in the paper's form `3m ≥ |Z| - 2|Z|/(K+1)`. -/
theorem IsPacking.card_ge {Z : Finset V} {P : Finset (Finset V)} {K : ℕ} (hP : IsPacking Γ Z P)
    (h : (K + 1) * #(Z \ cover P) ≤ 2 * #Z) :
    (#Z : ℝ) - 2 * #Z / (K + 1) ≤ 3 * #P := by
  have hsum := hP.card_sdiff_add
  have hK : (0 : ℝ) < K + 1 := by positivity
  have hR : ((K : ℝ) + 1) * #(Z \ cover P) ≤ 2 * #Z := by exact_mod_cast h
  have hsumR : (#(Z \ cover P) : ℝ) + 3 * #P = #Z := by exact_mod_cast hsum
  have : (#(Z \ cover P) : ℝ) ≤ 2 * #Z / (K + 1) := by
    rw [le_div_iff₀ hK]; linarith
  linarith

end Main

end Pack
end Cap
end Irrev
