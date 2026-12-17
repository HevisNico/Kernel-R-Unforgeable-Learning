import IrrevCapRemoval

/-!
# The geometric zero set: `θ(𝒢) = 0` exactly on hyperfinite families

Paragraph "The geometric zero set" of `capacity.tex` (PR 126).

* `CutsInto G K c`: one can cut at most `c` edges of `G` to leave connected components of at most
  `K` vertices. `cutsInto_iff_labelling`: equivalently, some partition of `V` into parts of at
  most `K` sites (a labelling `f : V → V`, `Peel.Admissible K f`) has at most `c` crossing edges.
* `Hyperfinite G`: the paper's definition, for every `ε > 0` one can cut at most `ε n` edges per
  graph to leave components of uniformly bounded size (`CutsInto (G i) K (ε n_i)` for one `K`).
  `hyperfinite_iff_labelling` restates it with partitions.
* `LocallyExpanding.mul_card_le`: summing boundaries over the parts of a partition into sets of
  size at most `K` counts each crossing edge at most twice, so `a|S| ≤ 2 (crossing edges)` for
  every `S` satisfying (4); hence `a s_{a,K}(G) ≤ 2ε` if `εn` edges suffice (`sAK_le_of_cut`).
* `theta_eq_zero_of_hyperfinite`, `hyperfinite_of_theta_eq_zero` (bounded degree) and
  `theta_eq_zero_iff_hyperfinite`: `θ(𝒢) = 0` iff `𝒢` is hyperfinite (degree at most `D`).
-/

namespace Irrev
namespace Cap

open Finset
open Irrev.Peel (edgesBetween crossingEdges Admissible)

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cutting at most `c` edges of `G` leaves connected components of at most `K` vertices. -/
def CutsInto (K : ℕ) (c : ℝ) : Prop :=
  ∃ E : Finset (Sym2 V), E ⊆ G.edgeFinset ∧ (#E : ℝ) ≤ c ∧
    ∀ v, {w | (G.deleteEdges (E : Set (Sym2 V))).Reachable v w}.ncard ≤ K

variable {G}

omit [Fintype V] [DecidableEq V] in
theorem eq_of_reachable_of_adj {ι : Type*} {Γ : SimpleGraph V} {f : V → ι}
    (h : ∀ u w, Γ.Adj u w → f u = f w) {u w : V} (hr : Γ.Reachable u w) : f u = f w := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- Cutting edges to leave small components is the same as a partition into small parts with
few crossing edges. -/
theorem cutsInto_iff_labelling (K : ℕ) (c : ℝ) :
    CutsInto G K c ↔ ∃ f : V → V, Admissible K f ∧ (#(crossingEdges G f) : ℝ) ≤ c := by
  constructor
  · rintro ⟨E, hE, hc, hcomp⟩
    set Γ := G.deleteEdges (E : Set (Sym2 V)) with hΓ
    set f : V → V := Peel.rep (fun v => Γ.connectedComponentMk v) with hf
    have hfeq : ∀ u w, f u = f w ↔ Γ.Reachable u w := fun u w => by
      rw [hf, Peel.rep_eq_rep_iff, SimpleGraph.ConnectedComponent.eq]
    refine ⟨f, ?_, ?_⟩
    · intro i
      by_cases hi : ∃ v, f v = i
      · obtain ⟨v, rfl⟩ := hi
        have hset : ((univ.filter (fun w => f w = f v) : Finset V) : Set V) =
            {w | Γ.Reachable v w} := by
          ext w
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
          rw [hfeq]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        rw [← Set.ncard_coe_finset, hset]
        exact hcomp v
      · push Not at hi
        have : univ.filter (fun w => f w = i) = ∅ := by
          ext w; simp [hi w]
        rw [this, card_empty]
        exact Nat.zero_le _
    · refine le_trans ?_ hc
      gcongr
      intro e he
      induction e using Sym2.ind with
      | _ u w =>
        rw [Peel.crossingEdges_mk] at he
        by_contra hnot
        apply he.2
        rw [hfeq]
        exact SimpleGraph.Adj.reachable (by
          rw [hΓ, SimpleGraph.deleteEdges_adj]
          exact ⟨he.1, hnot⟩)
  · rintro ⟨f, hadm, hc⟩
    refine ⟨crossingEdges G f, filter_subset _ _, hc, fun v => ?_⟩
    have hsub : {w | (G.deleteEdges (crossingEdges G f : Set (Sym2 V))).Reachable v w} ⊆
        ((univ.filter (fun w => f w = f v) : Finset V) : Set V) := by
      intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      refine (eq_of_reachable_of_adj (fun u w h => ?_) hw).symm
      rw [SimpleGraph.deleteEdges_adj] at h
      by_contra hne
      exact h.2 (by rw [mem_coe, Peel.crossingEdges_mk]; exact ⟨h.1, hne⟩)
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
      ((Set.ncard_coe_finset _).le.trans (hadm (f v)))

/-- Summing boundaries over the parts of a partition into sets of at most `K` sites: every `S`
satisfying (4) has `a |S| ≤ 2 (number of crossing edges)`. -/
theorem LocallyExpanding.mul_card_le {a : ℝ} {K : ℕ} {S : Finset V}
    (hS : LocallyExpanding G a K S) {f : V → V} (hf : Admissible K f) :
    a * #S ≤ 2 * (#(crossingEdges G f) : ℝ) := by
  set P := S.image f
  set F : V → Finset V := fun p => S.filter (fun v => f v = p) with hF
  set X := (S ×ˢ S).filter (fun q => G.Adj q.1 q.2 ∧ f q.1 ≠ f q.2) with hX
  have hcardS : (#S : ℝ) = ∑ p ∈ P, (#(F p) : ℝ) := by
    rw [card_eq_sum_card_image f S]; push_cast; rfl
  have hpart : ∀ p ∈ P, a * #(F p) ≤ (edgesBetween G (F p) (S \ F p) : ℝ) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    refine hS (F (f x)) (filter_subset _ _) (card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩) ?_
    refine (card_le_card ?_).trans (hf (f x))
    intro v hv
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ v, hv.2⟩
  have hXcard : #X = ∑ p ∈ P, edgesBetween G (F p) (S \ F p) := by
    rw [card_eq_sum_card_fiberwise (f := fun q : V × V => f q.1) (t := P)]
    · refine sum_congr rfl (fun p _ => ?_)
      unfold edgesBetween
      congr 1
      ext ⟨u, w⟩
      simp only [hX, hF, mem_filter, mem_product, mem_sdiff]
      constructor
      · rintro ⟨⟨⟨hu, hw⟩, hadj, hne⟩, rfl⟩
        exact ⟨⟨⟨hu, rfl⟩, hw, fun h => hne h.2.symm⟩, hadj⟩
      · rintro ⟨⟨⟨hu, rfl⟩, hw, hnot⟩, hadj⟩
        exact ⟨⟨⟨hu, hw⟩, hadj, fun h => hnot ⟨hw, h.symm⟩⟩, rfl⟩
    · intro q hq
      rw [mem_coe, hX, mem_filter, mem_product] at hq
      exact mem_coe.2 (mem_image_of_mem f hq.1.1)
  have hXle : #X ≤ 2 * #(crossingEdges G f) := by
    rw [Peel.two_mul_card_crossingEdges]
    apply card_le_card
    intro q hq
    rw [hX, mem_filter] at hq
    rw [mem_filter]
    exact ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, hq.2⟩
  calc a * #S = ∑ p ∈ P, a * (#(F p) : ℝ) := by rw [hcardS, mul_sum]
    _ ≤ ∑ p ∈ P, (edgesBetween G (F p) (S \ F p) : ℝ) := sum_le_sum hpart
    _ = #X := by rw [hXcard]; push_cast; rfl
    _ ≤ 2 * (#(crossingEdges G f) : ℝ) := by exact_mod_cast hXle

/-- `a s_{a,K}(G) ≤ 2ε` when a partition into parts of at most `K` sites has at most `ε n`
crossing edges. -/
theorem sAK_le_of_cut {a ε : ℝ} {K : ℕ} (ha : 0 < a) (hε : 0 ≤ ε) {f : V → V}
    (hf : Admissible K f) (hc : (#(crossingEdges G f) : ℝ) ≤ ε * Fintype.card V) :
    sAK G a K ≤ 2 * ε / a := by
  obtain ⟨S, hS, heq⟩ := exists_sAK (G := G) a K
  rw [heq, le_div_iff₀ ha]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero, zero_mul]; positivity
  · have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hpos
    have h1 := hS.mul_card_le hf
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    nlinarith

end Graph

section Family

variable {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]

/-- **Hyperfiniteness** (paper, "The geometric zero set"): for every `ε > 0` one can cut at most
`ε n` edges per graph to leave components of uniformly bounded size. -/
def Hyperfinite : Prop :=
  ∀ ε > 0, ∃ K : ℕ, ∀ i, CutsInto (G i) K (ε * Fintype.card (V i))

variable {G}

/-- Hyperfiniteness with partitions: for every `ε > 0` some `K` admits, in every graph, a
partition into parts of at most `K` sites with at most `ε n` crossing edges, i.e.
`lim_K sup_G a_K(G) = 0` in the notation of the first paper. -/
theorem hyperfinite_iff_labelling :
    Hyperfinite G ↔ ∀ ε > 0, ∃ K : ℕ, ∀ i, ∃ f : V i → V i, Admissible K f ∧
      (#(crossingEdges (G i) f) : ℝ) ≤ ε * Fintype.card (V i) := by
  simp only [Hyperfinite, cutsInto_iff_labelling]

/-- If `𝒢` is hyperfinite then `θ(𝒢) = 0` (no degree bound needed). -/
theorem theta_eq_zero_of_hyperfinite (h : Hyperfinite G) : theta G = 0 := by
  rw [hyperfinite_iff_labelling] at h
  refine le_antisymm (theta_le fun a ha => ?_) theta_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨K, hK⟩ := h (a * δ / 2) (by positivity)
  refine (thetaInner_le_supSAK a K).trans (supSAK_le (by positivity) fun i => ?_)
  obtain ⟨f, hf, hc⟩ := hK i
  have := sAK_le_of_cut ha (by positivity) hf hc
  rw [zero_add]
  calc sAK (G i) a K ≤ 2 * (a * δ / 2) / a := this
    _ = δ := by field_simp

/-- If `θ(𝒢) = 0` and all degrees are at most `D`, then `𝒢` is hyperfinite: take `a` small and
`K` large so that `s_{a,K}` is uniformly small, run the removal process and isolate the
remainder. -/
theorem hyperfinite_of_theta_eq_zero {D : ℕ} (hD : ∀ i v, (G i).degree v ≤ D)
    (h : theta G = 0) : Hyperfinite G := by
  rw [hyperfinite_iff_labelling]
  intro ε hε
  set a := ε / 2 with ha_def
  have ha : 0 < a := by positivity
  set δ := ε / (D + 1) with hδ_def
  have hD1 : (0 : ℝ) < D + 1 := by positivity
  have hδ : 0 < δ := by positivity
  have hinner : thetaInner G a < δ := by
    have := thetaInner_le_theta (G := G) ha
    rw [h] at this
    linarith
  obtain ⟨K, hK⟩ := exists_lt_of_ciInf_lt hinner
  refine ⟨max K 1, fun i => ?_⟩
  have hk : 1 ≤ max K 1 := le_max_right _ _
  have hs : sAK (G i) a (max K 1) ≤ δ :=
    ((le_supSAK a _ i).trans (supSAK_anti_K a (le_max_left K 1))).trans hK.le
  obtain ⟨S, hreach, hstop⟩ := exists_removal_terminal (G := G i) a (max K 1)
  obtain ⟨f, hf, hc⟩ := hreach.isolate hk (hD i)
  refine ⟨f, hf, ?_⟩
  set n : ℝ := (Fintype.card (V i) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hS : (#S : ℝ) ≤ n * δ :=
    (card_le_mul_sAK hstop).trans (mul_le_mul_of_nonneg_left hs hn)
  have hS0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have hDδ : (D : ℝ) * δ ≤ ε := by
    rw [hδ_def, mul_div_assoc', div_le_iff₀ hD1]
    nlinarith
  have hDS : (D : ℝ) * #S ≤ ε * n := by
    calc (D : ℝ) * #S ≤ D * (n * δ) := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)
      _ = (D * δ) * n := by ring
      _ ≤ ε * n := mul_le_mul_of_nonneg_right hDδ hn
  have : 2 * a * (n - #S) ≤ ε * n := by
    rw [ha_def]; nlinarith
  linarith

/-- **The geometric zero set.** For a family of graphs of degree at most `D`, `θ(𝒢) = 0` exactly
when `𝒢` is hyperfinite. -/
theorem theta_eq_zero_iff_hyperfinite {D : ℕ} (hD : ∀ i v, (G i).degree v ≤ D) :
    theta G = 0 ↔ Hyperfinite G :=
  ⟨hyperfinite_of_theta_eq_zero hD, theta_eq_zero_of_hyperfinite⟩

end Family

end Cap
end Irrev
