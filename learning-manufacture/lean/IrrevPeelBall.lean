import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Balls, induced regions and separated sets in a finite graph

Combinatorial toolkit for the section "Finding a region that expands" of the paper
"Can every local observer miss the arrow of time?" (`arrow.tex`, PR 126).

* `nbhd Γ S` is the closed neighbourhood `S ∪ N(S)` and `ball Γ j S` its `j`-th iterate, the set
  of vertices at graph distance at most `j` from `S` (`mem_ball_iff`, `mem_ball_singleton_iff_dist`).
* `restrict G H` is the induced subgraph of `G` on a vertex set `H`, kept on the vertex type `V`
  (vertices outside `H` become isolated). Balls of subsets of `H` in `restrict G H` are the balls
  "using distances in `H`" of the paper (`mem_ball_restrict_iff`, `restrict_eq_map_induce`).
* `ball_card_le`: `|B_j(S)| ≤ (D+1)^j |S|` when every degree is at most `D` (the paper's
  `v_j = (D+1)^j`).
* `Separated Γ r A`: pairwise distances greater than `r`; a maximal separated subset of `H`
  exists and its radius-`r` balls cover `H` (`exists_maximal_separated`); radius-`t` balls
  of a `2t`-separated set are pairwise disjoint (`Separated.disjoint_ball`).
-/

namespace Irrev
namespace Peel

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section Ball

variable (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- Closed neighbourhood `S ∪ N(S)` of a vertex set: the radius-one ball around `S`. -/
def nbhd (S : Finset V) : Finset V :=
  univ.filter (fun v => v ∈ S ∨ ∃ u ∈ S, Γ.Adj u v)

/-- `ball Γ j S = B_j(S)`: the vertices at graph distance at most `j` from `S`
(see `mem_ball_iff`). -/
def ball (j : ℕ) (S : Finset V) : Finset V := (nbhd Γ)^[j] S

variable {Γ}

@[simp] theorem mem_nbhd {S : Finset V} {v : V} :
    v ∈ nbhd Γ S ↔ v ∈ S ∨ ∃ u ∈ S, Γ.Adj u v := by
  simp [nbhd]

@[simp] theorem ball_zero (S : Finset V) : ball Γ 0 S = S := rfl

theorem ball_succ (j : ℕ) (S : Finset V) : ball Γ (j + 1) S = nbhd Γ (ball Γ j S) :=
  Function.iterate_succ_apply' _ _ _

theorem ball_one (S : Finset V) : ball Γ 1 S = nbhd Γ S := rfl

theorem ball_add (i j : ℕ) (S : Finset V) : ball Γ (i + j) S = ball Γ i (ball Γ j S) :=
  Function.iterate_add_apply _ _ _ _

theorem subset_nbhd (S : Finset V) : S ⊆ nbhd Γ S := fun _ hv => mem_nbhd.2 (Or.inl hv)

theorem nbhd_mono {S T : Finset V} (h : S ⊆ T) : nbhd Γ S ⊆ nbhd Γ T := by
  intro v hv
  rcases mem_nbhd.1 hv with hv | ⟨u, hu, huv⟩
  · exact mem_nbhd.2 (Or.inl (h hv))
  · exact mem_nbhd.2 (Or.inr ⟨u, h hu, huv⟩)

theorem ball_mono {S T : Finset V} (j : ℕ) (h : S ⊆ T) : ball Γ j S ⊆ ball Γ j T := by
  induction j with
  | zero => exact h
  | succ j ih => rw [ball_succ, ball_succ]; exact nbhd_mono ih

theorem subset_ball (j : ℕ) (S : Finset V) : S ⊆ ball Γ j S := by
  induction j with
  | zero => exact Subset.refl _
  | succ j ih => rw [ball_succ]; exact ih.trans (subset_nbhd _)

theorem ball_mono_radius {i j : ℕ} (h : i ≤ j) (S : Finset V) : ball Γ i S ⊆ ball Γ j S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, ball_add]
  exact subset_ball _ _

theorem mem_ball_of_walk_aux {S : Finset V} {u v : V} (p : Γ.Walk u v) (j : ℕ)
    (hu : u ∈ ball Γ j S) : v ∈ ball Γ (j + p.length) S := by
  induction p generalizing j with
  | nil => simpa using hu
  | cons h q ih =>
    have hw := ih (j + 1) (by rw [ball_succ]; exact mem_nbhd.2 (Or.inr ⟨_, hu, h⟩))
    rw [SimpleGraph.Walk.length_cons]
    rwa [add_assoc, add_comm 1] at hw

theorem mem_ball_of_walk {S : Finset V} {u v : V} {j : ℕ} (hu : u ∈ S) (p : Γ.Walk u v)
    (hp : p.length ≤ j) : v ∈ ball Γ j S := by
  have := mem_ball_of_walk_aux p 0 (by simpa using hu)
  rw [zero_add] at this
  exact ball_mono_radius hp S this

/-- Membership in `B_j(S)` is the existence of a walk of length at most `j` from `S`. -/
theorem mem_ball_iff {S : Finset V} {j : ℕ} {v : V} :
    v ∈ ball Γ j S ↔ ∃ u ∈ S, ∃ p : Γ.Walk u v, p.length ≤ j := by
  constructor
  · induction j generalizing v with
    | zero => intro hv; exact ⟨v, hv, SimpleGraph.Walk.nil, le_rfl⟩
    | succ j ih =>
      intro hv
      rw [ball_succ, mem_nbhd] at hv
      rcases hv with hv | ⟨w, hw, hwv⟩
      · obtain ⟨u, hu, p, hp⟩ := ih hv
        exact ⟨u, hu, p, by omega⟩
      · obtain ⟨u, hu, p, hp⟩ := ih hw
        exact ⟨u, hu, p.concat hwv, by rw [SimpleGraph.Walk.length_concat]; omega⟩
  · rintro ⟨u, hu, p, hp⟩
    exact mem_ball_of_walk hu p hp

theorem mem_ball_singleton_comm {j : ℕ} {u v : V} : v ∈ ball Γ j {u} ↔ u ∈ ball Γ j {v} := by
  constructor <;>
  · intro h
    obtain ⟨w, hw, p, hp⟩ := mem_ball_iff.1 h
    rw [mem_singleton] at hw
    subst hw
    exact mem_ball_of_walk (mem_singleton_self _) p.reverse (by rwa [SimpleGraph.Walk.length_reverse])

/-- `B_j(u)` is the set of vertices at graph distance at most `j` from `u` (unreachable vertices
have infinite distance). -/
theorem mem_ball_singleton_iff_dist {j : ℕ} {u v : V} :
    v ∈ ball Γ j {u} ↔ Γ.Reachable u v ∧ Γ.dist u v ≤ j := by
  constructor
  · intro h
    obtain ⟨w, hw, p, hp⟩ := mem_ball_iff.1 h
    rw [mem_singleton] at hw
    subst hw
    exact ⟨⟨p⟩, (SimpleGraph.dist_le p).trans hp⟩
  · rintro ⟨hr, hd⟩
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact mem_ball_of_walk (mem_singleton_self _) p (hp ▸ hd)

theorem reachable_of_mem_ball {j : ℕ} {u v : V} (h : v ∈ ball Γ j {u}) : Γ.Reachable u v :=
  (mem_ball_singleton_iff_dist.1 h).1

theorem mem_ball_ball {i j : ℕ} {S : Finset V} {x y : V} (hx : x ∈ ball Γ j S)
    (hy : y ∈ ball Γ i {x}) : y ∈ ball Γ (i + j) S := by
  rw [ball_add]
  exact ball_mono i (singleton_subset_iff.2 hx) hy

theorem mem_ball_of_mem_ball_singleton {j : ℕ} {S : Finset V} {u v : V} (hu : u ∈ S)
    (hv : v ∈ ball Γ j {u}) : v ∈ ball Γ j S :=
  ball_mono j (singleton_subset_iff.2 hu) hv

theorem ball_eq_biUnion (j : ℕ) (S : Finset V) : ball Γ j S = S.biUnion (fun u => ball Γ j {u}) := by
  ext v
  rw [mem_biUnion, mem_ball_iff]
  constructor
  · rintro ⟨u, hu, p, hp⟩
    exact ⟨u, hu, mem_ball_of_walk (mem_singleton_self u) p hp⟩
  · rintro ⟨u, hu, hv⟩
    obtain ⟨w, hw, p, hp⟩ := mem_ball_iff.1 hv
    rw [mem_singleton] at hw
    subst hw
    exact ⟨w, hu, p, hp⟩

/-- One step of the size bound: `|S ∪ N(S)| ≤ (D+1)|S|`. -/
theorem card_nbhd_le {D : ℕ} (hD : ∀ v, Γ.degree v ≤ D) (S : Finset V) :
    #(nbhd Γ S) ≤ (D + 1) * #S := by
  have hsub : nbhd Γ S ⊆ S ∪ S.biUnion (fun u => Γ.neighborFinset u) := by
    intro v hv
    rcases mem_nbhd.1 hv with hv | ⟨u, hu, huv⟩
    · exact mem_union_left _ hv
    · exact mem_union_right _ (mem_biUnion.2 ⟨u, hu, (Γ.mem_neighborFinset _ _).2 huv⟩)
  calc #(nbhd Γ S) ≤ #(S ∪ S.biUnion (fun u => Γ.neighborFinset u)) := card_le_card hsub
    _ ≤ #S + #(S.biUnion (fun u => Γ.neighborFinset u)) := card_union_le _ _
    _ ≤ #S + ∑ u ∈ S, #(Γ.neighborFinset u) := by gcongr; exact card_biUnion_le
    _ ≤ #S + ∑ _u ∈ S, D := by
        exact Nat.add_le_add_left (sum_le_sum fun u _ => hD u) _
    _ = (D + 1) * #S := by rw [sum_const, smul_eq_mul]; ring

/-- Ball size bound `|B_j(S)| ≤ v_j |S|` with `v_j = (D+1)^j`. -/
theorem card_ball_le {D : ℕ} (hD : ∀ v, Γ.degree v ≤ D) (j : ℕ) (S : Finset V) :
    #(ball Γ j S) ≤ (D + 1) ^ j * #S := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ball_succ, pow_succ]
    calc #(nbhd Γ (ball Γ j S)) ≤ (D + 1) * #(ball Γ j S) := card_nbhd_le hD _
      _ ≤ (D + 1) * ((D + 1) ^ j * #S) := by gcongr
      _ = (D + 1) ^ j * (D + 1) * #S := by ring

/-- `|B_j(v)| ≤ v_j = (D+1)^j`. -/
theorem card_ball_singleton_le {D : ℕ} (hD : ∀ v, Γ.degree v ≤ D) (j : ℕ) (v : V) :
    #(ball Γ j {v}) ≤ (D + 1) ^ j := by
  simpa using card_ball_le hD j {v}

end Ball

section Separated

variable (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- `A` is `r`-separated: distinct points of `A` are at graph distance greater than `r`
(`mem_ball_singleton_iff_dist`). -/
def Separated (r : ℕ) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → b ∉ ball Γ r {a}

variable {Γ}

/-- Adding a point outside `B_r(A)` keeps an `r`-separated set `r`-separated. -/
theorem Separated.insert_of_notMem {r : ℕ} {A : Finset V} {v : V} (hA : Separated Γ r A)
    (hv : v ∉ ball Γ r A) : Separated Γ r (insert v A) := by
  intro x hx y hy hxy
  rw [mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · rw [mem_ball_singleton_comm]
    exact fun h => hv (mem_ball_of_mem_ball_singleton hy h)
  · exact fun h => hv (mem_ball_of_mem_ball_singleton hx h)
  · exact hA x hx y hy hxy

/-- The radius-`r` balls of an inclusion-maximal `r`-separated subset `A` of `H` cover `H`. -/
theorem Separated.subset_ball_of_maximal {r : ℕ} {A H : Finset V} (hA : Separated Γ r A)
    (hmax : ∀ v ∈ H, v ∉ A → ¬ Separated Γ r (insert v A)) : H ⊆ ball Γ r A := by
  intro v hv
  by_contra hvA
  exact hmax v hv (fun h => hvA (subset_ball r A h)) (hA.insert_of_notMem hvA)

/-- A maximal `r`-separated subset of `H` exists, and its radius-`r` balls cover `H`. -/
theorem exists_maximal_separated (r : ℕ) (H : Finset V) :
    ∃ A ⊆ H, Separated Γ r A ∧ H ⊆ ball Γ r A := by
  classical
  obtain ⟨A, hA, hmax⟩ := exists_max_image (H.powerset.filter (Separated Γ r)) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset H, by simp [Separated]⟩⟩
  rw [mem_filter, mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, hA.2.subset_ball_of_maximal fun v hv hvA hsep => ?_⟩
  have := hmax (insert v A) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hv hA.1), hsep⟩)
  rw [card_insert_of_notMem hvA] at this
  omega

/-- Two points whose radius-`t` balls meet are at distance at most `2t`. -/
theorem mem_ball_two_mul_of_mem_ball {t : ℕ} {a b x : V} (ha : x ∈ ball Γ t {a})
    (hb : x ∈ ball Γ t {b}) : b ∈ ball Γ (2 * t) {a} := by
  rw [mem_ball_singleton_comm] at hb
  have := mem_ball_ball ha hb
  rwa [← two_mul] at this

/-- Radius-`t` balls around points at distance greater than `2t` are disjoint. -/
theorem disjoint_ball_of_notMem {t : ℕ} {a b : V} (h : b ∉ ball Γ (2 * t) {a}) :
    Disjoint (ball Γ t {a}) (ball Γ t {b}) :=
  disjoint_left.2 fun _ hxa hxb => h (mem_ball_two_mul_of_mem_ball hxa hxb)

/-- The radius-`t` balls around distinct points of a `2t`-separated set are disjoint. -/
theorem Separated.disjoint_ball {t : ℕ} {A : Finset V} (hA : Separated Γ (2 * t) A)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    Disjoint (ball Γ t {a}) (ball Γ t {b}) :=
  disjoint_ball_of_notMem (hA a ha b hb hab)

theorem Separated.pairwiseDisjoint {t : ℕ} {A : Finset V} (hA : Separated Γ (2 * t) A) :
    (A : Set V).PairwiseDisjoint (fun a => ball Γ t {a}) :=
  fun _ ha _ hb hab => hA.disjoint_ball ha hb hab

/-- Disjoint balls: `∑_{a ∈ A} |B_t(a)| = |⋃_{a ∈ A} B_t(a)| = |B_t(A)|`. -/
theorem Separated.sum_card_ball {t : ℕ} {A : Finset V} (hA : Separated Γ (2 * t) A) :
    ∑ a ∈ A, #(ball Γ t {a}) = #(ball Γ t A) := by
  rw [ball_eq_biUnion t A, card_biUnion hA.pairwiseDisjoint]

theorem Separated.mono {r : ℕ} {A B : Finset V} (hA : Separated Γ r A) (h : B ⊆ A) :
    Separated Γ r B :=
  fun a ha b hb hab => hA a (h ha) b (h hb) hab

end Separated

section Restrict

/-- The induced subgraph of `G` on `H`, kept on the vertex type `V`: vertices outside `H` are
isolated. Distances between points of `H` in `restrict G H` are the distances in the induced
subgraph on `H` (`mem_ball_restrict_iff`, `restrict_eq_map_induce`). -/
def restrict (G : SimpleGraph V) (H : Finset V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ u ∈ H ∧ w ∈ H
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

variable {G : SimpleGraph V} {H : Finset V}

omit [Fintype V] [DecidableEq V] in
@[simp] theorem restrict_adj {u w : V} : (restrict G H).Adj u w ↔ G.Adj u w ∧ u ∈ H ∧ w ∈ H :=
  Iff.rfl

omit [Fintype V] [DecidableEq V] in
theorem restrict_le : restrict G H ≤ G := fun _ _ h => h.1

omit [Fintype V] [DecidableEq V] in
/-- `restrict G H` is the induced subgraph `G[H]` pushed forward to `V`. -/
theorem restrict_eq_map_induce :
    restrict G H = (G.induce (H : Set V)).map (Function.Embedding.subtype _) := by
  ext u w
  simp only [restrict_adj, SimpleGraph.map_adj]
  constructor
  · rintro ⟨h, hu, hw⟩
    exact ⟨⟨u, mem_coe.2 hu⟩, ⟨w, mem_coe.2 hw⟩, h, rfl, rfl⟩
  · rintro ⟨⟨u', hu'⟩, ⟨w', hw'⟩, h, rfl, rfl⟩
    exact ⟨h, mem_coe.1 hu', mem_coe.1 hw'⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    DecidableRel (restrict G H).Adj :=
  fun u w => inferInstanceAs (Decidable (G.Adj u w ∧ u ∈ H ∧ w ∈ H))

variable [DecidableRel G.Adj]

theorem degree_restrict_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (v : V) :
    (restrict G H).degree v ≤ D :=
  (SimpleGraph.degree_le_of_le restrict_le).trans (hD v)

theorem nbhd_restrict_subset {S : Finset V} (hS : S ⊆ H) : nbhd (restrict G H) S ⊆ H := by
  intro v hv
  rcases mem_nbhd.1 hv with hv | ⟨_, _, huv⟩
  · exact hS hv
  · exact huv.2.2

theorem ball_restrict_subset {S : Finset V} (hS : S ⊆ H) (j : ℕ) : ball (restrict G H) j S ⊆ H := by
  induction j with
  | zero => exact hS
  | succ j ih => rw [ball_succ]; exact nbhd_restrict_subset ih

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem support_subset_of_restrict {u v : V} (p : (restrict G H).Walk u v) (hu : u ∈ H) :
    ∀ x ∈ p.support, x ∈ H := by
  induction p with
  | nil => intro x hx; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | cons h q ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih h.2.2 x hx

/-- Balls of `restrict G H` around a point of `H`: walks of `G` that stay inside `H`. -/
theorem mem_ball_restrict_iff {j : ℕ} {u v : V} (hu : u ∈ H) :
    v ∈ ball (restrict G H) j {u} ↔
      ∃ p : G.Walk u v, p.length ≤ j ∧ ∀ x ∈ p.support, x ∈ H := by
  rw [mem_ball_iff]
  constructor
  · rintro ⟨w, hw, p, hp⟩
    rw [mem_singleton] at hw
    subst hw
    refine ⟨p.mapLe restrict_le, by rwa [SimpleGraph.Walk.length_mapLe], ?_⟩
    rw [SimpleGraph.Walk.support_mapLe_eq_support]
    exact support_subset_of_restrict p hu
  · rintro ⟨p, hp, hsupp⟩
    have hedges : ∀ e ∈ p.edges, e ∈ (restrict G H).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        exact ⟨p.adj_of_mem_edges he, hsupp x (p.fst_mem_support_of_mem_edges he),
          hsupp y (p.snd_mem_support_of_mem_edges he)⟩
    exact ⟨u, mem_singleton_self u, p.transfer _ hedges,
      by rwa [SimpleGraph.Walk.length_transfer]⟩

end Restrict

end Peel
end Irrev
