import IrrevMatrixNoise

/-!
# Lemma 5 on the prescribed graph

Instantiation of the abstract Lemma 5 (`exists_rows_independent`, `exists_kWiseUniform_noise`)
on a finite graph `H` of maximum degree at most `D` (the induced subgraph `H` of the section
"Finding a region that expands"; distances are graph distances in `H`, possibly infinite
between components):

* rows are the centers `A`, columns the sources `B` (finite sets of vertices);
* row `a` may use source `b` when `edist a b ≤ r`;
* the auxiliary graph joins distinct centers at distance at most `2r`; two centers sharing a
  source within distance `r` are joined by the triangle inequality;
* a ball of radius `t` has at most `v_t = (D + 1) ^ t` vertices (`card_ball_le`), so the
  auxiliary degree is at most `v_{2r}`.

The expansion count `|B ∩ B_r(S)| ≥ u |S|` derived in the proof of Lemma 5 from (12) and
`B_{2s}(B) = H` is taken as the interface hypothesis `SourceExpansion` (proved in the peel
part).  The condition on `u` is the paper's `u ≥ 2 log₂ v_{2r} + 4`.
-/

open Finset

namespace Irrev.Matrix

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)

/-- The closed ball of radius `t` in the graph distance of `H`. -/
noncomputable def ball (x : V) (t : ℕ) : Finset V := {y | H.edist x y ≤ t}

omit [DecidableEq V] in
theorem mem_ball {x y : V} {t : ℕ} : y ∈ ball H x t ↔ H.edist x y ≤ t := by
  simp [ball]

omit [Fintype V] [DecidableEq V] in
/-- A vertex at distance exactly `t + 1` has a neighbour at distance at most `t`. -/
theorem exists_prev {x y : V} {t : ℕ} (h : H.edist x y = (t + 1 : ℕ)) :
    ∃ z, H.edist x z ≤ t ∧ H.Adj z y := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h
  have hq : p.reverse.length = t + 1 := by rw [SimpleGraph.Walk.length_reverse, hp]
  generalize p.reverse = q at hq
  cases q with
  | nil => simp at hq
  | cons hyz r =>
    refine ⟨_, ?_, hyz.symm⟩
    rw [SimpleGraph.edist_comm]
    refine (SimpleGraph.edist_le r).trans ?_
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hq
    rw [hq]

/-- **Ball sizes.** With maximum degree at most `D`, a ball of radius `t` has at most
`v_t = (D + 1) ^ t` vertices. -/
theorem card_ball_le [DecidableRel H.Adj] {D : ℕ} (hD : ∀ v, #{w | H.Adj v w} ≤ D)
    (x : V) (t : ℕ) : #(ball H x t) ≤ (D + 1) ^ t := by
  induction t with
  | zero =>
    have : ball H x 0 = {x} := by
      ext y
      rw [mem_ball, Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff, eq_comm]
    simp [this]
  | succ t ih =>
    have hsub : ball H x (t + 1) ⊆
        (ball H x t).biUnion (fun z => insert z ({w | H.Adj z w} : Finset V)) := by
      intro y hy
      rw [mem_ball] at hy
      rw [Finset.mem_biUnion]
      by_cases hyt : H.edist x y ≤ t
      · exact ⟨y, (mem_ball H).2 hyt, Finset.mem_insert_self _ _⟩
      · have heq : H.edist x y = (t + 1 : ℕ) := by
          generalize H.edist x y = e at hy hyt
          induction e using ENat.recTopCoe with
          | top => simp at hy
          | coe n =>
            norm_cast at hy hyt ⊢
            omega
        obtain ⟨z, hz, hzy⟩ := exists_prev H heq
        exact ⟨z, (mem_ball H).2 hz, Finset.mem_insert_of_mem (by simp [hzy])⟩
    calc #(ball H x (t + 1))
        ≤ #((ball H x t).biUnion (fun z => insert z ({w | H.Adj z w} : Finset V))) :=
          Finset.card_le_card hsub
      _ ≤ ∑ z ∈ ball H x t, #(insert z ({w | H.Adj z w} : Finset V)) := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ ball H x t, (D + 1) := by
          refine Finset.sum_le_sum (fun z _ => (Finset.card_insert_le _ _).trans ?_)
          exact Nat.add_le_add_right (hD z) 1
      _ = #(ball H x t) * (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (D + 1) ^ t * (D + 1) := Nat.mul_le_mul_right _ ih
      _ = (D + 1) ^ (t + 1) := by rw [pow_succ]

/-- The auxiliary graph on the centers: distinct centers at distance at most `2r`. -/
def auxGraph (A : Finset V) (r : ℕ) : SimpleGraph A where
  Adj a b := a ≠ b ∧ H.edist a b ≤ (2 * r : ℕ)
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [SimpleGraph.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

noncomputable instance (A : Finset V) (r : ℕ) : DecidableRel (auxGraph H A r).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ H.edist a b ≤ (2 * r : ℕ)))

/-- The paper's expansion count `|B ∩ B_r(S)| ≥ u |S|` (display in the proof of Lemma 5,
derived there from (12) and `B_{2s}(B) = H`): every nonempty set `S` of at most `k` centers
has at least `u * #S` sources within distance `r`. -/
def SourceExpansion (A B : Finset V) (r k : ℕ) (u : ℝ) : Prop :=
  ∀ S ⊆ A, S.Nonempty → #S ≤ k → u * #S ≤ #{b ∈ B | ∃ a ∈ S, H.edist a b ≤ r}

omit [Fintype V] [DecidableEq V] in
/-- If every source is within distance `r` of `S`, all sources are counted. -/
theorem card_sources_of_cover {B S : Finset V} {r : ℕ}
    (h : ∀ b ∈ B, ∃ a ∈ S, H.edist a b ≤ r) :
    #{b ∈ B | ∃ a ∈ S, H.edist a b ≤ r} = #B := by
  rw [Finset.filter_true_of_mem h]

/-- **Lemma 5 on the graph.** Let `H` have maximum degree at most `D`, let `A` (centers) and
`B` (sources) be finite vertex sets, and suppose `|B ∩ B_r(S)| ≥ u |S|` for every nonempty
set `S` of at most `k` centers, with `u ≥ 2 log₂ v_{2r} + 4`, `v_{2r} = (D + 1) ^ (2r)`.  Then
there are `m ≥ |A| / 2` centers `T` and a binary matrix `A₀` with rows `T` and columns `B`,
each row using only sources within distance `r`, such that every set of at most `k` rows is
linearly independent.  Consequently the noise `A₀ U + E` (`U` uniform on `B`, independent
`Bernoulli(p)` flips) is `k`-wise uniform, and `dim (im A₀) ≤ |B|`. -/
theorem exists_matrix_on_graph [DecidableRel H.Adj] {D : ℕ} (hD : ∀ v, #{w | H.Adj v w} ≤ D)
    (A B : Finset V) {r k : ℕ} {u : ℝ}
    (hu : 2 * Real.logb 2 (((D + 1) ^ (2 * r) : ℕ) : ℝ) + 4 ≤ u)
    (hexp : SourceExpansion H A B r k u) :
    ∃ T : Finset A, #A ≤ 2 * #T ∧ ∃ A₀ : Matrix T B (ZMod 2),
      (∀ (a : T) (b : B), A₀ a b ≠ 0 → H.edist ((a : A) : V) (b : V) ≤ r) ∧
      RowsIndependent k A₀ ∧
      (∀ p : ℝ, KWiseUniform k (noiseLaw A₀ (bernProd p))) ∧
      Module.finrank (ZMod 2) (LinearMap.range A₀.mulVecLin) ≤ #B := by
  let allowed : A → B → Prop := fun a b => H.edist (a : V) (b : V) ≤ r
  have hsep : ∀ i j c, i ≠ j → allowed i c → allowed j c → (auxGraph H A r).Adj i j := by
    intro i j c hij hi hj
    refine ⟨hij, ?_⟩
    calc H.edist (i : V) (j : V) ≤ H.edist (i : V) (c : V) + H.edist (c : V) (j : V) :=
          SimpleGraph.edist_triangle
      _ ≤ (r : ℕ∞) + r := by
          rw [SimpleGraph.edist_comm (u := (c : V))]
          exact add_le_add hi hj
      _ = ((2 * r : ℕ) : ℕ∞) := by push_cast; ring
  have hdeg : ∀ a : A, #{b | (auxGraph H A r).Adj a b} ≤ (D + 1) ^ (2 * r) := by
    intro a
    refine le_trans ?_ (card_ball_le H hD (a : V) (2 * r))
    refine Finset.card_le_card_of_injOn (fun b : A => (b : V)) ?_ Subtype.val_injective.injOn
    intro b hb
    have hb' : (auxGraph H A r).Adj a b := by simpa using hb
    exact (mem_ball H).2 hb'.2
  have hΔ : 1 ≤ (D + 1) ^ (2 * r) := Nat.one_le_pow _ _ (Nat.succ_pos D)
  have hexp' : ∀ S, CutConnected (auxGraph H A r) S → #S ≤ k →
      u * #S ≤ #(cols allowed S) := by
    intro S hS hSk
    have hmap : #(S.map (Function.Embedding.subtype (· ∈ A))) = #S := Finset.card_map _
    have h := hexp (S.map (Function.Embedding.subtype (· ∈ A)))
      (by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
        exact y.2)
      (hS.1.map) (by rw [hmap]; exact hSk)
    rw [hmap] at h
    have hcols : #{b ∈ B | ∃ a ∈ S.map (Function.Embedding.subtype (· ∈ A)),
        H.edist a b ≤ r} = #(cols allowed S) := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ B)) (s := cols allowed S)]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, cols, allowed]
      constructor
      · rintro ⟨hxB, a, ⟨a', ha', rfl⟩, hax⟩
        exact ⟨⟨x, hxB⟩, ⟨a', ha', hax⟩, rfl⟩
      · rintro ⟨b, ⟨a', ha', hab⟩, rfl⟩
        exact ⟨b.2, a', ⟨a', ha', rfl⟩, hab⟩
    rw [hcols] at h
    exact h
  obtain ⟨T, hT, A₀, hsupp, hind, hk, hdim⟩ :=
    exists_kWiseUniform_noise allowed (auxGraph H A r) hsep hdeg hΔ hu hexp'
  refine ⟨T, by simpa using hT, A₀, ?_, hind, hk, by simpa using hdim⟩
  intro a b hab
  by_contra h
  exact hab (hsupp a b h)

end Graph

/-! ### The hypotheses are satisfiable -/

/-- Non-vacuity: on the complete graph with `1024` vertices (`D = 1023`), taking every vertex
as a center and as a source, `r = 1`, `k = 23` and `u = 44 = 2 log₂ 1024² + 4`, the
hypotheses of `exists_matrix_on_graph` hold. -/
theorem complete_graph_hypotheses :
    (∀ v : Fin 1024, #{w | (⊤ : SimpleGraph (Fin 1024)).Adj v w} ≤ 1023) ∧
    2 * Real.logb 2 (((1023 + 1) ^ (2 * 1) : ℕ) : ℝ) + 4 ≤ (44 : ℝ) ∧
    SourceExpansion (⊤ : SimpleGraph (Fin 1024)) Finset.univ Finset.univ 1 23 44 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have : ({w | (⊤ : SimpleGraph (Fin 1024)).Adj v w} : Finset (Fin 1024)) =
        Finset.univ.erase v := by
      ext w
      simp [eq_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  · have h : (((1023 + 1) ^ (2 * 1) : ℕ) : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  · intro S _ hS hSk
    obtain ⟨a, ha⟩ := hS
    rw [card_sources_of_cover _ (fun b _ => ⟨a, ha, by
      rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
      by_cases h : a = b
      · exact Or.inr h
      · exact Or.inl h⟩), Finset.card_univ, Fintype.card_fin]
    have hS23 : (#S : ℝ) ≤ 23 := by exact_mod_cast hSk
    push_cast
    linarith

example : ∃ T : Finset (Finset.univ : Finset (Fin 1024)), 1024 ≤ 2 * #T ∧
    ∃ A₀ : Matrix T (Finset.univ : Finset (Fin 1024)) (ZMod 2), RowsIndependent 23 A₀ ∧
      KWiseUniform 23 (noiseLaw A₀ (bernProd (1 / 32))) := by
  obtain ⟨h1, h2, h3⟩ := complete_graph_hypotheses
  obtain ⟨T, hT, A₀, -, hind, hk, -⟩ :=
    exists_matrix_on_graph (⊤ : SimpleGraph (Fin 1024)) h1 Finset.univ Finset.univ h2 h3
  exact ⟨T, by simpa using hT, A₀, hind, hk _⟩

end Irrev.Matrix
