import IrrevNetworkSystems
import IrrevPeelLemma5

/-! # Placing the three systems on a graph

The last step of "Putting the systems on the network" in `arrow.tex`: on a graph of maximum degree
`≤ D` with `a_K(G) ≥ a`, the peeling part's region (`Peel.exists_regionData`) and Lemma 5's matrix
(`Matrix.exists_matrix_on_graph`) give a layout of the sites in the sense of
`IrrevNetworkSystems`:

* the rows `T` of the matrix are centers; the three members of the triple of a center (three
  distinct sites within distance `2` of it, `RegionData.centers_triple`) form the three groups,
  and the triples of distinct centers are disjoint (`RegionData.centers_disjoint`);
* the columns are the sources `B`; a nonzero entry links a center to a source within distance
  `r = 2s + j` (`s = 8 (D+1)^4`, `j` from `Peel.exists_growth_radius`), so every rule is local at
  range `R = r + 2`;
* all other sites are reset sites.

`exists_layout` packages the result: `m ≥ c₀ n` with `c₀ = a / (2 D (D+1)^4)`, `4 dim W ≤ m`,
and the group noise is `⌊K / (D+1)^j⌋`-wise uniform.
-/

noncomputable section

open scoped Matrix

namespace Irrev
namespace Network

open Finset

section Walks

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem inBall_of_walk {G Γ : SimpleGraph V} (hle : Γ ≤ G) {u v : V} (p : Γ.Walk u v) {R : ℕ}
    (h : p.length ≤ R) : InBall G R u v :=
  ⟨p.mapLe hle, by rw [SimpleGraph.Walk.length_mapLe]; exact h⟩

theorem walk_of_mem_ball {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {c x : V} {j : ℕ}
    (h : x ∈ Peel.ball Γ j {c}) : ∃ p : Γ.Walk c x, p.length ≤ j := by
  obtain ⟨u, hu, p, hp⟩ := Peel.mem_ball_iff.1 h
  rw [mem_singleton] at hu
  subst hu
  exact ⟨p, hp⟩

omit [Fintype V] [DecidableEq V] in
theorem walk_of_edist_le {Γ : SimpleGraph V} {u v : V} {r : ℕ} (h : Γ.edist u v ≤ r) :
    ∃ p : Γ.Walk u v, p.length ≤ r := by
  have hr : Γ.Reachable u v :=
    SimpleGraph.edist_ne_top_iff_reachable.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top r) h)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  refine ⟨p, ?_⟩
  rw [← hp] at h
  exact_mod_cast h

end Walks

section Cut

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The peeling part's cut hypothesis is the positive part's `a ≤ a_K(G)`. -/
theorem cutHypothesis_of_le_aK {K : ℕ} (hK : 1 ≤ K) {a : ℝ} (ha : a ≤ aK G K) :
    Peel.CutHypothesis G K a := by
  intro f hf
  have hc : IsBlockLabeling f (max K 1) := by rw [max_eq_left hK]; exact hf
  exact mul_card_le_cutEdges (G := G) ha hc

/-- `a_K(G) ≥ a > 0` forces a nonempty graph. -/
theorem card_pos_of_le_aK {K : ℕ} {a : ℝ} (ha0 : 0 < a) (ha : a ≤ aK G K) :
    0 < Fintype.card V := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · exfalso
    unfold aK at ha
    rw [h, Nat.cast_zero, div_zero] at ha
    linarith
  · exact h

end Cut

/-- **Placement of the layout.** For `D ≥ 1` and `a > 0` there are a range `R` and a constant
`C` such that on every graph of maximum degree `≤ D` with `a_K(G) ≥ a`, `K ≥ 8 (D+1)^4`, there is
a layout with `m` triples, sources `B` and matrix `A₁` such that both rules are local at range
`R`, the group noise is `⌊K / C⌋`-wise uniform, `4 dim (im A₁) ≤ m`, and
`m ≥ a n / (2 D (D+1)^4)`. -/
theorem exists_layout (D : ℕ) (hD0 : 0 < D) {a : ℝ} (ha : 0 < a) :
    ∃ R C : ℕ, 0 < C ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], MaxDegreeLE G D → ∀ K, 8 * (D + 1) ^ 4 ≤ K → a ≤ aK G K →
      0 < Fintype.card V ∧
      ∃ (m : ℕ) (Rs : Type u) (_ : Fintype Rs) (_ : DecidableEq Rs)
        (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2)),
        (∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c) ∧
        (∀ v, InBall G R v (sitePermOf e cycPerm v)) ∧
        Observer.KWiseUniform (K / C) (groupNoise B A₁) ∧
        4 * Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) ≤ m ∧
        a / (2 * D * (D + 1) ^ 4) * Fintype.card V ≤ m := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hγ : 0 < a / (2 * D) := by positivity
  obtain ⟨j, hj⟩ := Peel.exists_growth_radius hγ D (8 * (D + 1) ^ 4)
  have hv4 : 0 < (D + 1) ^ 4 := by positivity
  refine ⟨2 * (8 * (D + 1) ^ 4) + j + 2, (D + 1) ^ j, by positivity, ?_⟩
  intro V _ _ G _ hdeg K hK haK
  classical
  have hn := card_pos_of_le_aK ha haK
  refine ⟨hn, ?_⟩
  have hcut := cutHypothesis_of_le_aK (G := G) (by omega : 1 ≤ K) haK
  obtain ⟨H, A, B, hreg⟩ := Peel.exists_regionData hdeg hD0 ha hK hcut
  have hΓdeg : ∀ v, #{w | (Peel.restrict G H).Adj v w} ≤ D := by
    intro v
    rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
    exact Peel.degree_restrict_le hdeg v
  -- Lemma 5's expansion hypothesis from the covering estimate of the region
  have hexp : Matrix.SourceExpansion (Peel.restrict G H) A B (2 * (8 * (D + 1) ^ 4) + j)
      (K / (D + 1) ^ j)
      ((1 + a / (2 * D)) ^ j / (((D + 1) ^ (2 * (8 * (D + 1) ^ 4)) : ℕ) : ℝ)) := by
    intro S hSA _ hSk
    refine (hreg.covering hdeg ha.le (hSA.trans hreg.centers_subset) hSk).trans ?_
    exact_mod_cast card_le_card fun b hb => by
      rw [mem_inter] at hb
      obtain ⟨u, hu, p, hp⟩ := Peel.mem_ball_iff.1 hb.2
      rw [mem_filter]
      exact ⟨hb.1, u, hu, (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)⟩
  obtain ⟨T, hAT, A₀, hloc, -, hkw, -⟩ :=
    Matrix.exists_matrix_on_graph (Peel.restrict G H) hΓdeg A B hj hexp
  -- the triples
  have htri : ∀ c : A, ∃ f : Fin 3 → V, Function.Injective f ∧
      ∀ i, f i ∈ Peel.ball (Peel.restrict G H) 2 {(c : V)} := by
    intro c
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := hreg.centers_triple c c.2
    refine ⟨![x, y, z], ?_, ?_⟩
    · intro i i' h
      fin_cases i <;> fin_cases i' <;>
        first
        | rfl
        | exact absurd h (by simpa using hxy)
        | exact absurd h (by simpa using hxz)
        | exact absurd h (by simpa using hyz)
        | exact absurd h (by simpa using hxy.symm)
        | exact absurd h (by simpa using hxz.symm)
        | exact absurd h (by simpa using hyz.symm)
    · intro i
      fin_cases i <;> simpa
  choose trip htinj htmem using htri
  set m := Fintype.card T with hm
  let eT : T ≃ Fin m := Fintype.equivFin T
  let φ : Fin 3 × Fin m → V := fun p => trip ((eT.symm p.2 : T) : A) p.1
  have hφ : Function.Injective φ := by
    rintro ⟨i, t⟩ ⟨i', t'⟩ h
    have hcc : ((eT.symm t : T) : A) = ((eT.symm t' : T) : A) := by
      by_contra hne
      have hdisj := hreg.centers_disjoint (mem_coe.2 ((eT.symm t : T) : A).2)
        (mem_coe.2 ((eT.symm t' : T) : A).2) (fun h' => hne (Subtype.ext h'))
      have h' : trip ((eT.symm t : T) : A) i = trip ((eT.symm t' : T) : A) i' := h
      exact Finset.disjoint_left.1 hdisj (htmem _ i) (by rw [h']; exact htmem _ i')
    have htt : t = t' := eT.symm.injective (Subtype.ext hcc)
    subst htt
    have hii : i = i' := htinj _ h
    rw [hii]
  -- the layout
  let Rs := {v : V // v ∉ Set.range φ}
  let e : V ≃ (Fin 3 × Fin m) ⊕ Rs :=
    (Equiv.sumCompl (fun v => v ∈ Set.range φ)).symm.trans
      ((Equiv.ofInjective φ hφ).symm.sumCongr (Equiv.refl _))
  have he : ∀ p, e.symm (.inl p) = φ p := by
    intro p
    simp [e]
  let A₁ : Matrix (Fin m) B (ZMod 2) := A₀.submatrix eT.symm id
  have hR : 4 ≤ 2 * (8 * (D + 1) ^ 4) + j + 2 := by omega
  refine ⟨m, Rs, inferInstance, inferInstance, e, B, A₁, ?_, ?_, ?_, ?_, ?_⟩
  · -- locality of the source links
    intro p c hpc
    rw [he]
    obtain ⟨w, hw⟩ := walk_of_edist_le (hloc (eT.symm p.2) c hpc)
    obtain ⟨p1, hp1⟩ := walk_of_mem_ball (htmem ((eT.symm p.2 : T) : A) p.1)
    refine inBall_of_walk Peel.restrict_le (p1.reverse.append w) ?_
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  · -- locality of the site permutation
    intro v
    rcases hv : e v with p | r
    · have hv' : v = φ p := by rw [← he p, ← hv, Equiv.symm_apply_apply]
      have hsp : sitePermOf e cycPerm v = φ (cycPerm p.1, p.2) := by
        rw [hv', ← he, sitePermOf_inl, he]
      rw [hsp, hv']
      obtain ⟨p1, hp1⟩ := walk_of_mem_ball (htmem ((eT.symm p.2 : T) : A) p.1)
      obtain ⟨p2, hp2⟩ := walk_of_mem_ball (htmem ((eT.symm p.2 : T) : A) (cycPerm p.1))
      refine inBall_of_walk Peel.restrict_le (p1.reverse.append p2) ?_
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      omega
    · have hv' : v = e.symm (.inr r) := by rw [← hv, Equiv.symm_apply_apply]
      rw [hv', sitePermOf_inr]
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · -- `k`-wise uniformity of the group noise (Lemma 5), reindexed by `T ≃ Fin m`
    have hgn : groupNoise B A₁ = fun z : Cyclic.Word m =>
        Matrix.noiseLaw A₀ (Matrix.bernProd (1 / 32)) (fun w => z (eT w)) := by
      funext z
      unfold groupNoise Matrix.noiseLaw
      refine sum_congr rfl fun U _ => ?_
      congr 1
      unfold Matrix.bernProd
      refine Fintype.prod_equiv eT.symm _ _ fun t => ?_
      rw [Pi.sub_apply, Pi.sub_apply, Equiv.apply_symm_apply]
      rfl
    have hobs : Observer.KWiseUniform (K / (D + 1) ^ j)
        (Matrix.noiseLaw A₀ (Matrix.bernProd (1 / 32))) :=
      Observer.kWiseUniform_iff_inv.2 fun S hS a => hkw (1 / 32) S hS a
    rw [hgn]
    exact kWiseUniform_relabel eT.symm hobs
  · -- `4 dim W ≤ m`
    have hrank : Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) ≤ #B := by
      refine (LinearMap.finrank_range_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have h8 := hreg.card_sources_le
    have hAT' : #A ≤ 2 * m := by rw [hm, Fintype.card_coe]; exact hAT
    omega
  · -- `m ≥ c₀ n`
    have h1 := hreg.card_region
    have h2 : (#H : ℝ) ≤ ((D : ℝ) + 1) ^ 4 * #A := by exact_mod_cast hreg.card_region_le
    have hAT' : (#A : ℝ) ≤ 2 * m := by
      have : #A ≤ 2 * m := by rw [hm, Fintype.card_coe]; exact hAT
      exact_mod_cast this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc a * Fintype.card V ≤ D * #H := h1
      _ ≤ D * (((D : ℝ) + 1) ^ 4 * #A) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ D * (((D : ℝ) + 1) ^ 4 * (2 * m)) := by gcongr
      _ = m * (2 * D * ((D : ℝ) + 1) ^ 4) := by ring

end Network
end Irrev
