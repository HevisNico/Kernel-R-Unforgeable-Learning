import IrrevPositiveBlocks
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Cutting the graph controls the boundary, eq. (4)

Main results
* `card_ball_le`: on a graph of degree at most `D`, `|B_R(v)| ≤ (D+1)^R`.
* `exists_cut_edge_near`: a walk leaving the block of its start crosses a cut edge, one of whose
  endpoints is within the walk's length of the start.
* `numBoundary_le`: `b ≤ 2 (D+1)^R · #(crossing edges)` for every partition.
* `exists_labeling_boundary_le`: eq. (4), for a minimizing partition into sets of at most `k`
  sites, `b / n ≤ 2 (D+1)^R a_k(G)`.
* `aK_nonneg`, `aK_antitone`, `aK_le`: basic properties of `a_k(G)`;
  `hyperfinite_iff_tendsto`: `Hyperfinite` is the limit statement
  `lim_{k → ∞} sup_{G ∈ 𝒢} a_k(G) = 0` of the paper for families of bounded degree.
-/

noncomputable section

namespace Irrev.Positive

open Finset Irrev

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Balls grow at most by a factor `D + 1` per step. -/
theorem card_ball_le {D : ℕ} (hD : MaxDegreeLE G D) (R : ℕ) (v : V) :
    (ball G R v).card ≤ (D + 1) ^ R := by
  induction R generalizing v with
  | zero =>
    refine le_trans (card_le_one.2 fun a ha b hb => ?_) (by simp)
    obtain ⟨p, hp⟩ := mem_ball.1 ha
    obtain ⟨q, hq⟩ := mem_ball.1 hb
    rw [← SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp),
      ← SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hq)]
  | succ R ih =>
    have hsub : ball G (R + 1) v ⊆ insert v ((G.neighborFinset v).biUnion (ball G R)) := by
      intro w hw
      obtain ⟨p, hp⟩ := mem_ball.1 hw
      cases p with
      | nil => exact mem_insert_self _ _
      | @cons _ u _ h p' =>
        refine mem_insert_of_mem (mem_biUnion.2 ⟨u, ?_, mem_ball.2 ⟨p', ?_⟩⟩)
        · simpa using h
        · simp only [SimpleGraph.Walk.length_cons] at hp; omega
    calc (ball G (R + 1) v).card
        ≤ (insert v ((G.neighborFinset v).biUnion (ball G R))).card := card_le_card hsub
      _ ≤ 1 + ∑ u ∈ G.neighborFinset v, (ball G R u).card := by
          refine (card_insert_le _ _).trans ?_
          rw [add_comm]
          exact Nat.add_le_add_left card_biUnion_le 1
      _ ≤ 1 + D * (D + 1) ^ R := by
          refine Nat.add_le_add_left ?_ 1
          refine (sum_le_card_nsmul _ _ _ fun u _ => ih u).trans ?_
          rw [smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.mul_le_mul_right _ (hD v)
      _ ≤ (D + 1) ^ (R + 1) := by
          have : 1 ≤ (D + 1) ^ R := Nat.one_le_pow _ _ (Nat.succ_pos D)
          rw [pow_succ]
          nlinarith

omit [Fintype V] [DecidableRel G.Adj] in
/-- A walk ending outside the block of its start crosses a cut edge `{a, a'}` whose endpoint
`a` reaches the start within the walk's length. -/
theorem exists_cut_edge_near (c : V → V) {v w : V} (p : G.Walk v w) (h : c w ≠ c v) :
    ∃ a a', G.Adj a a' ∧ c a ≠ c a' ∧ ∃ q : G.Walk a v, q.length ≤ p.length := by
  induction p with
  | nil => exact absurd rfl h
  | @cons v u w hvu p' ih =>
    by_cases hu : c u = c v
    · obtain ⟨a, a', had, hca, q, hq⟩ := ih (hu ▸ h)
      refine ⟨a, a', had, hca, q.concat hvu.symm, ?_⟩
      rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons]
      omega
    · exact ⟨v, u, hvu, Ne.symm hu, SimpleGraph.Walk.nil, by simp⟩

/-- The sites within distance `R` of an endpoint of the edge `e`. -/
def edgeNbhd (G : SimpleGraph V) (R : ℕ) : Sym2 V → Finset V :=
  Sym2.lift ⟨fun a a' => ball G R a ∪ ball G R a', fun _ _ => union_comm _ _⟩

theorem card_edgeNbhd_le {D : ℕ} (hD : MaxDegreeLE G D) (R : ℕ) (e : Sym2 V) :
    (edgeNbhd G R e).card ≤ 2 * (D + 1) ^ R := by
  induction e using Sym2.ind with
  | _ a a' =>
    unfold edgeNbhd
    rw [Sym2.lift_mk]
    refine (card_union_le _ _).trans ?_
    have := card_ball_le hD R a
    have := card_ball_le hD R a'
    omega

/-- Every boundary site lies within distance `R` of an endpoint of a crossing edge. -/
theorem boundary_subset (R : ℕ) (c : V → V) :
    boundary G R c ⊆ (cutEdges G c).biUnion (edgeNbhd G R) := by
  intro v hv
  simp only [boundary, mem_filter, mem_univ, true_and, not_subset] at hv
  obtain ⟨w, hw, hwc⟩ := hv
  obtain ⟨p, hp⟩ := mem_ball.1 hw
  have hcw : c w ≠ c v := fun h => hwc (mem_block.2 h)
  obtain ⟨a, a', had, hca, q, hq⟩ := exists_cut_edge_near c p hcw
  refine mem_biUnion.2 ⟨s(a, a'), ?_, ?_⟩
  · simp only [cutEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.map_mk, Sym2.mk_isDiag_iff]
    exact ⟨had, hca⟩
  · unfold edgeNbhd
    rw [Sym2.lift_mk]
    exact mem_union_left _ (mem_ball.2 ⟨q, hq.trans hp⟩)

/-- `b ≤ 2 (D+1)^R · #(crossing edges)`: every omitted site lies within range of a cut endpoint. -/
theorem numBoundary_le {D : ℕ} (hD : MaxDegreeLE G D) (R : ℕ) (c : V → V) :
    numBoundary G R c ≤ 2 * (D + 1) ^ R * (cutEdges G c).card := by
  unfold numBoundary
  calc (boundary G R c).card ≤ ((cutEdges G c).biUnion (edgeNbhd G R)).card :=
        card_le_card (boundary_subset R c)
    _ ≤ ∑ e ∈ cutEdges G c, (edgeNbhd G R e).card := card_biUnion_le
    _ ≤ (cutEdges G c).card • (2 * (D + 1) ^ R) :=
        sum_le_card_nsmul _ _ _ fun e _ => card_edgeNbhd_le hD R e
    _ = 2 * (D + 1) ^ R * (cutEdges G c).card := by rw [smul_eq_mul, mul_comm]

variable (G) in
theorem aK_nonneg (k : ℕ) : 0 ≤ aK G k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Eq. (4): a minimizing partition into sets of at most `k` sites has
`b / n ≤ 2 (D+1)^R a_k(G)`. -/
theorem exists_labeling_boundary_le {D : ℕ} (hD : MaxDegreeLE G D) (R k : ℕ) :
    ∃ c : V → V, IsBlockLabeling c (max k 1) ∧
      (numBoundary G R c : ℝ) / Fintype.card V ≤ 2 * (D + 1) ^ R * aK G k := by
  obtain ⟨c, hc, hcard⟩ := exists_minCrossing G k
  refine ⟨c, hc, ?_⟩
  have h := numBoundary_le hD R c
  rw [hcard] at h
  unfold aK
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast h

/-! ## Properties of `a_k(G)` -/

variable (G) in
theorem minCrossing_antitone : Antitone (minCrossing G) := by
  intro k k' hkk'
  obtain ⟨c, hc, hcard⟩ := exists_minCrossing G k
  rw [← hcard]
  exact minCrossing_le G fun i => (hc i).trans (max_le_max hkk' le_rfl)

variable (G) in
theorem aK_antitone : Antitone (aK G) := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.2 (minCrossing_antitone G h)) (Nat.cast_nonneg _)

variable (G) in
/-- A crude bound: `a_k(G) ≤ D` on a graph of degree at most `D`. -/
theorem aK_le {D : ℕ} (hD : MaxDegreeLE G D) (k : ℕ) : aK G k ≤ D := by
  have h1 : minCrossing G k ≤ G.edgeFinset.card :=
    (minCrossing_le G (isBlockLabeling_id _ (le_max_right _ _))).trans (card_filter_le _ _)
  have h2 : 2 * G.edgeFinset.card ≤ Fintype.card V * D := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact (sum_le_card_nsmul _ _ _ fun v _ => hD v).trans (by simp)
  unfold aK
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact Nat.cast_nonneg _
  · rw [div_le_iff₀ (Nat.cast_pos.2 hn)]
    have : (minCrossing G k : ℝ) * 2 ≤ D * Fintype.card V := by
      exact_mod_cast (by nlinarith : minCrossing G k * 2 ≤ D * Fintype.card V)
    nlinarith [Nat.cast_nonneg (α := ℝ) (minCrossing G k)]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- For a family of bounded degree, `Hyperfinite` is the paper's definition
`lim_{k → ∞} sup_{G ∈ 𝒢} a_k(G) = 0`. -/
theorem hyperfinite_iff_tendsto {ι : Type*} (𝒢 : ι → FinGraph) {D : ℕ}
    (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ Filter.Tendsto (fun k => ⨆ i, aK (𝒢 i).G k) Filter.atTop (nhds 0) := by
  have hbdd : ∀ k, BddAbove (Set.range fun i => aK (𝒢 i).G k) :=
    fun k => ⟨D, by rintro _ ⟨i, rfl⟩; exact aK_le _ (hD i) k⟩
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := h (ε / 2) (half_pos hε)
    refine ⟨k, fun k' hk' => ?_⟩
    have hle : (⨆ i, aK (𝒢 i).G k') ≤ ε / 2 :=
      Real.iSup_le (fun i => (aK_antitone _ hk').trans (hk i)) (half_pos hε).le
    have hge : 0 ≤ ⨆ i, aK (𝒢 i).G k' := Real.iSup_nonneg fun i => aK_nonneg _ k'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hge]
    linarith
  · intro h ε hε
    obtain ⟨k, hk⟩ := h ε hε
    refine ⟨k, fun i => ?_⟩
    have h1 := hk k le_rfl
    have hge : 0 ≤ ⨆ i, aK (𝒢 i).G k := Real.iSup_nonneg fun i => aK_nonneg _ k
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hge] at h1
    exact ((le_ciSup (hbdd k) i).trans h1.le)

end Irrev.Positive
