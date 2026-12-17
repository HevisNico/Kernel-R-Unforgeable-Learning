import IrrevCapPackTriples
import IrrevCapPackMatrix
import IrrevPeelLemma5

/-!
# Lemma 4 of `capacity.tex`: a local binary matrix on nearly all of an expanding region

Section "Using nearly all of an expanding region" of the paper "How much irreversibility can
local observations miss?" (`capacity.tex`, PR 126): Lemma 4 ("Local binary matrix") with the
paragraphs "Packing the triples", "Placing the sources", "Proof of Lemma 4, continued" and
"Deleting short dependencies".

* `ExpandsInside G S a K` is the constraint of eq. (4): every `F ⊆ S` with `1 ≤ |F| ≤ K` has at
  least `a|F|` edges to `S \ F`. It gives the growth `|B_1(F)| ≥ (1 + a/D)|F|` inside `G[S]`
  (`ExpandsInside.expansion`) and components of `G[S]` with more than `K` sites
  (`ExpandsInside.lt_card_component`), hence a packing of `S` by disjoint triples of diameter at
  most four missing at most `2|S|/(K+1)` sites (`ExpandsInside.exists_packing`).
* `exists_constants`: the integers `s` (`12/(s+1) ≤ η`) and `j`
  (`u = (1+a/D)^j / v_{2s} ≥ 2 log₂ v_{2r} + log₂ (4/η)`, `r = 2s + j`) of the proof.
* `lemma4_core`: the construction with these constants, for any packing satisfying the paper's
  count and any choice of one center per triple.
* `lemma4_forall_centers` and `lemma4` (the paper's statement): constants `K₀, r, C` depending only
  on `D, a, η` such that, for `K ≥ K₀` and `S` satisfying (4), there are `m` disjoint triples with
  `3m ≥ (1 - η)(|S| - 2|S|/(K+1))` and a binary matrix with one row per triple, at most `η m`
  columns indexed by sites of `S`, nonzero entries within distance `r` of the row's center (in
  `G[S]`), and every set of at most `⌊K/C⌋` rows independent over `ZMod 2`.

Distances are those of the induced subgraph `restrict G S` (`Irrev.Peel.ball`), `v_t = (D+1)^t`.
-/

open Finset
open Irrev.Peel Irrev.Matrix

namespace Irrev
namespace Cap

universe u

section Expansion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Eq. (4) of `capacity.tex`.** Inside the selected region `S`, every `F ⊆ S` with
`1 ≤ |F| ≤ K` has at least `a|F|` edges to `S \ F`. The boundary `|∂_{G[S]} F|` is counted as
`edgesBetween G F (S \ F)`, the number of ordered adjacent pairs `(x, y)` with `x ∈ F` and
`y ∈ S \ F`; since `F` and `S \ F` are disjoint this is exactly the number of edges between them.
The region `S` witnesses `s_{a,K}(G) ≥ |S|/n`. -/
def ExpandsInside (S : Finset V) (a : ℝ) (K : ℕ) : Prop :=
  ∀ F ⊆ S, 1 ≤ #F → #F ≤ K → a * #F ≤ (edgesBetween G F (S \ F) : ℝ)

variable {G}

omit [Fintype V] in
/-- The empty region is allowed in (4). -/
theorem expandsInside_empty (a : ℝ) (K : ℕ) : ExpandsInside G ∅ a K := by
  intro F hF h1 _
  rw [subset_empty] at hF
  subst hF
  simp at h1

omit [Fintype V] in
theorem ExpandsInside.mono {S : Finset V} {a a' : ℝ} {K K' : ℕ} (h : ExpandsInside G S a K)
    (ha : a' ≤ a) (hK : K' ≤ K) : ExpandsInside G S a' K' := by
  intro F hF h1 hFK
  have h' := h F hF h1 (hFK.trans hK)
  have : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
  nlinarith

omit [Fintype V] in
/-- (4) is the stopping condition of the first-wave peeling, with `2a` in place of `a`. -/
theorem ExpandsInside.peelStable {S : Finset V} {a : ℝ} {K : ℕ} (h : ExpandsInside G S a K) :
    PeelStable G K (2 * a) S := by
  intro F hF hne hFK
  have := h F hF hne.card_pos hFK
  linarith

/-- **Growth inside `S`.** With degrees at most `D`, (4) gives `|B_1(F)| ≥ (1 + a/D)|F|` for
`F ⊆ S`, `|F| ≤ K`, balls in `G[S]`: the new sites receive the `a|F|` boundary edges, at most `D`
each. -/
theorem ExpandsInside.expansion {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {S : Finset V} {a : ℝ}
    {K : ℕ} (h : ExpandsInside G S a K) : Expansion12 G S K (a / D) := by
  have h' := h.peelStable.expansion hD
  rwa [mul_div_mul_left a (D : ℝ) two_ne_zero] at h'

/-- Every component of `G[S]` has more than `K` vertices (a smaller one has empty boundary). -/
theorem ExpandsInside.lt_card_component {S : Finset V} {a : ℝ} {K : ℕ} (ha : 0 < a)
    (h : ExpandsInside G S a K) {v : V} (hv : v ∈ S) :
    K < #(univ.filter ((restrict G S).Reachable v)) :=
  h.peelStable.card_component (by linarith) hv

/-- The component of `v` inside `S`, computed in `G[S]`. -/
theorem comp_restrict_eq {S : Finset V} {v : V} (hv : v ∈ S) :
    Pack.comp (restrict G S) S v = univ.filter ((restrict G S).Reachable v) := by
  ext y
  rw [Pack.mem_comp, mem_filter, Pack.restrict_restrict_of_subset subset_rfl]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨mem_univ y, h⟩
  · rintro ⟨-, h⟩
    obtain ⟨p⟩ := h
    exact ⟨support_subset_of_restrict p hv y p.end_mem_support, ⟨p⟩⟩

/-- **Packing the triples.** A region satisfying (4) with `a > 0` has a packing by disjoint
triples, each in a radius-two ball of `G[S]` (diameter at most four), with
`(K + 1)(|S| - 3 M₀) ≤ 2|S|`: at most two sites are lost per component, and each component has
more than `K` sites. -/
theorem ExpandsInside.exists_packing {S : Finset V} {a : ℝ} {K : ℕ} (ha : 0 < a)
    (h : ExpandsInside G S a K) :
    ∃ P : Finset (Finset V), Pack.IsPacking (restrict G S) S P ∧
      (K + 1) * #(S \ Pack.cover P) ≤ 2 * #S :=
  Pack.exists_packing (fun x hx => by rw [comp_restrict_eq hx]; exact h.lt_card_component ha hx)

/-- The boundary count of (4) is the number of edges of `G` (as unordered pairs) with one end in
`F` and the other in `S \ F`. -/
theorem edgesBetween_sdiff_eq_card_edges (S F : Finset V) :
    edgesBetween G F (S \ F) =
      #(G.edgeFinset.filter (fun e => ∃ x ∈ F, ∃ y ∈ S \ F, e = s(x, y))) := by
  unfold edgesBetween
  refine card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [mem_filter, mem_product] at hp
    rw [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hp.2, x, hp.1.1, y, hp.1.2, rfl⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
    rw [mem_filter, mem_product] at hp hp'
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp.1.1 (mem_sdiff.1 hp'.1.2).2
  · intro e he
    rw [mem_filter] at he
    obtain ⟨he, x, hx, y, hy, rfl⟩ := he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, he⟩, rfl⟩

/-- In the complete graph every `F` has `|F|(n - |F|)` edges to its complement. -/
theorem edgesBetween_top_compl (F : Finset V) :
    edgesBetween (⊤ : SimpleGraph V) F (univ \ F) = #F * (Fintype.card V - #F) := by
  unfold edgesBetween
  rw [filter_true_of_mem, card_product, card_univ_sdiff]
  rintro ⟨x, y⟩ hxy
  rw [mem_product, mem_sdiff] at hxy
  exact fun h => hxy.2.2 (h ▸ hxy.1)

/-- Satisfiability of (4): in the complete graph on `n` vertices the whole vertex set satisfies
(4) with `a = n - K` (positive when `K < n`). -/
theorem expandsInside_top (K : ℕ) :
    ExpandsInside (⊤ : SimpleGraph V) univ ((Fintype.card V : ℝ) - K) K := by
  intro F _ _ hFK
  rw [edgesBetween_top_compl, Nat.cast_mul, Nat.cast_sub (card_le_univ F)]
  have hFK' : (#F : ℝ) ≤ K := by exact_mod_cast hFK
  have hF0 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
  nlinarith

example : ExpandsInside (⊤ : SimpleGraph (Fin 5)) univ 3 2 := by
  have := expandsInside_top (V := Fin 5) 2
  norm_num at this
  exact this

end Expansion

section Constants

/-- **The constants of Lemma 4.** For `D ≥ 1`, `a > 0` and `η > 0` there are integers `s` with
`12/(s+1) ≤ η` and `j` with `u = (1+a/D)^j / v_{2s} ≥ 2 log₂ v_{2r} + log₂ (4/η)`, `r = 2s + j`,
`v_t = (D+1)^t`: the left side grows exponentially in `j`, the right side linearly. -/
theorem exists_constants {D : ℕ} (hD0 : 0 < D) {a η : ℝ} (ha : 0 < a) (hη0 : 0 < η) :
    ∃ s j : ℕ, 12 ≤ η * (s + 1) ∧
      2 * Real.logb 2 (((D + 1) ^ (2 * (2 * s + j)) : ℕ) : ℝ) + Real.logb 2 (4 / η) ≤
        (1 + a / D) ^ j / (((D + 1) ^ (2 * s) : ℕ) : ℝ) := by
  set s := ⌈12 / η⌉₊ with hsdef
  have hs : 12 ≤ η * (s + 1) := by
    have h1 : 12 / η ≤ s := Nat.le_ceil _
    have h2 : 12 ≤ η * s := by rwa [div_le_iff₀ hη0, mul_comm] at h1
    nlinarith
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
  have hγ : 0 < a / D := by positivity
  set L := Real.logb 2 ((D : ℝ) + 1)
  obtain ⟨j, hj⟩ := exists_linear_le_pow_div (q := 1 + a / D)
    (W := (((D + 1) ^ (2 * s) : ℕ) : ℝ)) (by linarith) (by positivity) (4 * L)
    (8 * s * L + Real.logb 2 (4 / η))
  refine ⟨s, j, hs, ?_⟩
  have : 2 * Real.logb 2 (((D + 1) ^ (2 * (2 * s + j)) : ℕ) : ℝ) + Real.logb 2 (4 / η) =
      4 * L * j + (8 * s * L + Real.logb 2 (4 / η)) := by
    push_cast
    rw [Real.logb_pow]
    push_cast
    ring
  rw [this]
  exact hj

end Constants

section Range

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Distances in `G[S]` dominate distances in `G`: a ball of `G[S]` lies in the ball of `G` of the
same radius (so ranges measured in `G[S]` bound ranges in `G`). -/
theorem ball_restrict_subset_ball (S : Finset V) (j : ℕ) (T : Finset V) :
    ball (restrict G S) j T ⊆ ball G j T := by
  intro v hv
  obtain ⟨x, hx, p, hp⟩ := mem_ball_iff.1 hv
  exact mem_ball_iff.2 ⟨x, hx, p.mapLe restrict_le, by rwa [SimpleGraph.Walk.length_mapLe]⟩

end Range

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distinct triples of a packing have distinct centers. -/
theorem center_injective {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {S : Finset V}
    {P : Finset (Finset V)}
    (hP : Pack.IsPacking Γ S P) {cen : Finset V → V} (hcen : ∀ t ∈ P, cen t ∈ t)
    {t t' : Finset V} (ht : t ∈ P) (ht' : t' ∈ P) (h : cen t = cen t') : t = t' := by
  by_contra hne
  have hd : Disjoint t t' := hP.disjoint (mem_coe.2 ht) (mem_coe.2 ht') hne
  exact disjoint_left.1 hd (hcen t ht) (h ▸ hcen t' ht')

variable (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- The auxiliary graph on the triples of `P`: distinct triples whose centers are within
distance `ρ`. -/
def auxGraph (P : Finset (Finset V)) (cen : Finset V → V) (ρ : ℕ) :
    SimpleGraph {t // t ∈ P} where
  Adj t t' := t ≠ t' ∧ cen t'.1 ∈ ball Γ ρ {cen t.1}
  symm := ⟨fun _ _ h => ⟨h.1.symm, mem_ball_singleton_comm.1 h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (P : Finset (Finset V)) (cen : Finset V → V) (ρ : ℕ) :
    DecidableRel (auxGraph Γ P cen ρ).Adj :=
  fun t t' => inferInstanceAs (Decidable (t ≠ t' ∧ cen t'.1 ∈ ball Γ ρ {cen t.1}))

/-- The allowed entries: a source `b ∈ B` within distance `ρ` of the center of the triple. -/
def allowedNear (P : Finset (Finset V)) (B : Finset V) (cen : Finset V → V) (ρ : ℕ) :
    {t // t ∈ P} → {b // b ∈ B} → Prop :=
  fun t b => (b : V) ∈ ball Γ ρ {cen t.1}

instance (P : Finset (Finset V)) (B : Finset V) (cen : Finset V → V) (ρ : ℕ) :
    ∀ t b, Decidable (allowedNear Γ P B cen ρ t b) :=
  fun t b => inferInstanceAs (Decidable ((b : V) ∈ ball Γ ρ {cen t.1}))

variable {Γ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Proof of Lemma 4 with explicit constants.** Let `D ≥ 1`, `a > 0`, `0 < η < 1/4`, `s` with
`12/(s+1) ≤ η`, and `j` with `(1+a/D)^j / v_{2s} ≥ 2 log₂ v_{2r} + log₂(4/η)` where
`r = 2s + j`, `v_t = (D+1)^t`. Let `K ≥ max(4, s)`, let `S` satisfy (4), and let `P₀` be a
packing of `S` by triples with `(K + 1)(|S| - 3|P₀|) ≤ 2|S|`, with one center chosen in each
triple. Then there are `P ⊆ P₀` with `|P| ≥ (1 - η)|P₀|` and `|S| ≤ 12|P|`, a set `B ⊆ S` of
sources (a maximal `2s`-separated set of `G[S]`) with `|B|(s+1) ≤ |S|` and `|B| ≤ η|P|`, and a
binary matrix with rows `P` and columns `B` whose nonzero entries lie within distance `r` of the
row's center in `G[S]`, such that every set of at most `⌊K / v_j⌋` rows is independent over
`ZMod 2`. -/
theorem lemma4_core {D K s j : ℕ} {a η : ℝ} (hD : ∀ v, G.degree v ≤ D) (hD0 : 0 < D)
    (hη0 : 0 < η) (hη : η < 1 / 4) (hs : 12 ≤ η * (s + 1))
    (hj : 2 * Real.logb 2 (((D + 1) ^ (2 * (2 * s + j)) : ℕ) : ℝ) + Real.logb 2 (4 / η) ≤
        (1 + a / D) ^ j / (((D + 1) ^ (2 * s) : ℕ) : ℝ))
    (ha : 0 < a) (hK4 : 4 ≤ K) (hKs : s ≤ K) {S : Finset V} (hS : ExpandsInside G S a K)
    {P₀ : Finset (Finset V)} (hP₀ : Pack.IsPacking (restrict G S) S P₀)
    (hP₀card : (K + 1) * #(S \ Pack.cover P₀) ≤ 2 * #S)
    (cen : Finset V → V) (hcen : ∀ t ∈ P₀, cen t ∈ t) :
    ∃ P ⊆ P₀, (1 - η) * #P₀ ≤ #P ∧ #S ≤ 12 * #P ∧
      ∃ B ⊆ S, #B * (s + 1) ≤ #S ∧ (#B : ℝ) ≤ η * #P ∧
      ∃ A : Matrix {t // t ∈ P} {b // b ∈ B} (ZMod 2),
        (∀ t b, A t b ≠ 0 → (b : V) ∈ ball (restrict G S) (2 * s + j) {cen t}) ∧
        RowsIndependent (K / (D + 1) ^ j) A := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
  have hγ : 0 < a / D := by positivity
  have hexp : Expansion12 G S K (a / D) := hS.expansion hD
  -- the sources: a maximal `2s`-separated set of `G[S]`
  obtain ⟨B, hBS, hBsep, hBcov⟩ := exists_maximal_separated (Γ := restrict G S) (2 * s) S
  obtain ⟨-, -, hBcard, -⟩ := sources_spec hexp hγ hKs hBS hBsep hBcov
  -- the abstract setting of the deletion step
  have hsep : ∀ i i' c, i ≠ i' → allowedNear (restrict G S) P₀ B cen (2 * s + j) i c →
      allowedNear (restrict G S) P₀ B cen (2 * s + j) i' c →
      (auxGraph (restrict G S) P₀ cen (2 * (2 * s + j))).Adj i i' :=
    fun i i' c hne hi hi' => ⟨hne, mem_ball_two_mul_of_mem_ball hi hi'⟩
  have hinj : ∀ t t' : {t // t ∈ P₀}, cen t.1 = cen t'.1 → t = t' := fun t t' h =>
    Subtype.ext (center_injective hP₀ hcen t.2 t'.2 h)
  have hdeg : ∀ x : {t // t ∈ P₀},
      #{y | (auxGraph (restrict G S) P₀ cen (2 * (2 * s + j))).Adj x y} ≤
        (D + 1) ^ (2 * (2 * s + j)) := by
    intro x
    refine (card_le_card_of_injOn (fun y : {t // t ∈ P₀} => cen y.1)
      (t := ball (restrict G S) (2 * (2 * s + j)) {cen x.1}) ?_ ?_).trans
      (card_ball_singleton_le (fun v => degree_restrict_le hD v) _ _)
    · intro y hy
      exact (mem_filter.1 hy).2.2
    · intro y _ y' _ h
      exact hinj y y' h
  have hΔ1 : 1 ≤ (D + 1) ^ (2 * (2 * s + j)) := Nat.one_le_pow _ _ (Nat.succ_pos D)
  have hη1 : η ≤ 1 := by linarith
  have hexpS : ∀ S' : Finset {t // t ∈ P₀},
      CutConnected (auxGraph (restrict G S) P₀ cen (2 * (2 * s + j))) S' →
      #S' ≤ K / (D + 1) ^ j →
      (1 + a / D) ^ j / (((D + 1) ^ (2 * s) : ℕ) : ℝ) * #S' ≤
        #(cols (allowedNear (restrict G S) P₀ B cen (2 * s + j)) S') := by
    intro S' _ hS'k
    set Cs := S'.image (fun t : {t // t ∈ P₀} => cen t.1) with hCsdef
    have hCs : #Cs = #S' := card_image_of_injective _ (fun t t' h => hinj t t' h)
    have hCsS : Cs ⊆ S := by
      intro x hx
      obtain ⟨t, -, rfl⟩ := mem_image.1 hx
      exact hP₀.subset t.1 t.2 (hcen t.1 t.2)
    have hcovr := covering_estimate_div hD hexp hγ.le hBcov hCsS (hCs ▸ hS'k)
    have hsub : B ∩ ball (restrict G S) (2 * s + j) Cs ⊆
        (cols (allowedNear (restrict G S) P₀ B cen (2 * s + j)) S').map
          (Function.Embedding.subtype _) := by
      intro c hc
      obtain ⟨hcB, hcb⟩ := mem_inter.1 hc
      rw [ball_eq_biUnion, mem_biUnion] at hcb
      obtain ⟨x, hx, hcx⟩ := hcb
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      refine mem_map.2 ⟨⟨c, hcB⟩, ?_, rfl⟩
      simp only [cols, mem_filter, mem_univ, true_and]
      exact ⟨t, ht, hcx⟩
    have hle := card_le_card hsub
    rw [card_map] at hle
    have hleR : (#(B ∩ ball (restrict G S) (2 * s + j) Cs) : ℝ) ≤
        #(cols (allowedNear (restrict G S) P₀ B cen (2 * s + j)) S') := by
      exact_mod_cast hle
    rw [← hCs]
    exact hcovr.trans hleR
  obtain ⟨A0, hA0, T, hTcard, hzero, -⟩ :=
    Pack.exists_rows_independent_eta (allowedNear (restrict G S) P₀ B cen (2 * s + j))
      (auxGraph (restrict G S) P₀ cen (2 * (2 * s + j))) hsep hdeg hΔ1 hη0 hη1 hj hexpS
  -- the retained triples
  set P : Finset (Finset V) := T.map (Function.Embedding.subtype _) with hPdef
  have hPP₀ : P ⊆ P₀ := by
    intro t ht
    obtain ⟨t', -, rfl⟩ := mem_map.1 ht
    exact t'.2
  have hPcard : #P = #T := card_map _
  have hR : Fintype.card {t // t ∈ P₀} = #P₀ := Fintype.card_coe P₀
  let ψ : {t // t ∈ P} → {t // t ∈ P₀} := fun t => ⟨t.1, hPP₀ t.2⟩
  have hψinj : Function.Injective ψ := fun t t' h =>
    Subtype.ext (congrArg (fun x : {t // t ∈ P₀} => x.1) h)
  have hψT : ∀ t, ψ t ∈ T := by
    intro t
    obtain ⟨t', ht', h⟩ := mem_map.1 t.2
    have : t' = ψ t := Subtype.ext h
    rw [← this]
    exact ht'
  let A : Matrix {t // t ∈ P} {b // b ∈ B} (ZMod 2) := fun t b => A0 (ψ t) b
  have hind : RowsIndependent (K / (D + 1) ^ j) A := by
    intro Q hQ
    refine linearIndependent_of_sum_ne_zero A Q (fun Q' hQ' hne => ?_)
    have h := hzero (Q'.map ⟨ψ, hψinj⟩)
      (by
        intro x hx
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx
        exact hψT y)
      (hne.map) (by rw [card_map]; exact (card_le_card hQ').trans hQ)
    rw [sum_map] at h
    exact h
  -- the counts
  have hsum := hP₀.card_sdiff_add
  have h5 : #S ≤ 5 * #P₀ := by
    have : 5 * #(S \ Pack.cover P₀) ≤ (K + 1) * #(S \ Pack.cover P₀) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hTR : (1 - η) * #P₀ ≤ #P := by rw [hPcard, ← hR]; exact hTcard
  have h12R : (#S : ℝ) ≤ 12 * #P := by
    have h5R : (#S : ℝ) ≤ 5 * #P₀ := by exact_mod_cast h5
    have hP0 : (0 : ℝ) ≤ #P₀ := Nat.cast_nonneg _
    nlinarith
  have h12 : #S ≤ 12 * #P := by exact_mod_cast h12R
  have hBη : (#B : ℝ) ≤ η * #P := by
    have hBR : (#B : ℝ) * (s + 1) ≤ #S := by exact_mod_cast hBcard
    have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
    have e1 : 12 * (#B : ℝ) ≤ η * (s + 1) * #B := mul_le_mul_of_nonneg_right hs hB0
    have e2 : η * ((#B : ℝ) * (s + 1)) ≤ η * #S := mul_le_mul_of_nonneg_left hBR hη0.le
    have e3 : η * (#S : ℝ) ≤ η * (12 * #P) := mul_le_mul_of_nonneg_left h12R hη0.le
    nlinarith
  refine ⟨P, hPP₀, hTR, h12, B, hBS, hBcard, hBη, A, ?_, hind⟩
  intro t b hb
  by_contra hno
  exact hb (hA0 (ψ t) b hno)

end Core

section Main

/-- **Lemma 4 of `capacity.tex`, for every choice of centers.** Fix `D ≥ 1`, `a > 0` and
`0 < η < 1/4`. There are constants `K₀, r, C` (with `1 ≤ C ≤ K₀`) depending only on `D, a, η`
such that: for every graph of maximum degree at most `D`, every `K ≥ K₀` and every `S`
satisfying (4), there is a packing `P₀` of `S` by disjoint triples of diameter at most four in
`G[S]` with `3|P₀| ≥ |S| - 2|S|/(K+1)`, and for every choice of one center per triple there are
`m` retained triples `P ⊆ P₀`, `m ≥ (1 - η)|P₀|`, so that (11) `3m ≥ (1-η)(|S| - 2|S|/(K+1))`
and `m ≥ |S|/12` hold, a set `B ⊆ S` of at most `η m` sources and a binary matrix with rows `P`
and columns `B`, nonzero entries within distance `r` (in `G[S]`) of the row's center, in which
every set of at most `⌊K/C⌋` rows is linearly independent over `ZMod 2`. -/
theorem lemma4_forall_centers (D : ℕ) (hD0 : 0 < D) {a η : ℝ} (ha : 0 < a) (hη0 : 0 < η)
    (hη : η < 1 / 4) :
    ∃ K₀ r C : ℕ, 1 ≤ C ∧ C ≤ K₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ D) → ∀ (K : ℕ) (S : Finset V), K₀ ≤ K → ExpandsInside G S a K →
        ∃ P₀ : Finset (Finset V), Pack.IsPacking (restrict G S) S P₀ ∧
          (#S : ℝ) - 2 * #S / (K + 1) ≤ 3 * #P₀ ∧
          ∀ cen : Finset V → V, (∀ t ∈ P₀, cen t ∈ t) →
          ∃ P ⊆ P₀, (1 - η) * #P₀ ≤ #P ∧
            (1 - η) * ((#S : ℝ) - 2 * #S / (K + 1)) ≤ 3 * #P ∧ #S ≤ 12 * #P ∧
            ∃ B ⊆ S, (#B : ℝ) ≤ η * #P ∧
            ∃ A : Matrix {t // t ∈ P} {b // b ∈ B} (ZMod 2),
              (∀ t b, A t b ≠ 0 → (b : V) ∈ ball (restrict G S) r {cen t}) ∧
              RowsIndependent (K / C) A := by
  obtain ⟨s, j, hs, hj⟩ := exists_constants hD0 ha hη0
  refine ⟨max 4 (max s ((D + 1) ^ j)), 2 * s + j, (D + 1) ^ j,
    Nat.one_le_pow _ _ (Nat.succ_pos D), le_max_of_le_right (le_max_right _ _), ?_⟩
  intro V _ _ G _ hD K S hK hS
  have hK4 : 4 ≤ K := (le_max_left _ _).trans hK
  have hKs : s ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  obtain ⟨P₀, hP₀, hP₀card⟩ := hS.exists_packing ha
  have h11₀ := hP₀.card_ge hP₀card
  refine ⟨P₀, hP₀, h11₀, fun cen hcen => ?_⟩
  obtain ⟨P, hPP₀, hPcard, h12, B, hBS, -, hBη, A, hA, hind⟩ :=
    lemma4_core hD hD0 hη0 hη hs hj ha hK4 hKs hS hP₀ hP₀card cen hcen
  refine ⟨P, hPP₀, hPcard, ?_, h12, B, hBS, hBη, A, hA, hind⟩
  have h1η : (0 : ℝ) ≤ 1 - η := by linarith
  calc (1 - η) * ((#S : ℝ) - 2 * #S / (K + 1)) ≤ (1 - η) * (3 * #P₀) :=
        mul_le_mul_of_nonneg_left h11₀ h1η
    _ = 3 * ((1 - η) * #P₀) := by ring
    _ ≤ 3 * #P := by linarith

/-- **Lemma 4 of `capacity.tex` ("Local binary matrix").** Fix `D ≥ 1`, `a > 0` and
`0 < η < 1/4`. There are constants `K₀, r, C` (with `1 ≤ C ≤ K₀`, so `⌊K/C⌋ ≥ 1`) depending
only on `D, a, η` with the following property. Suppose `G` has maximum degree at most `D`,
`K ≥ K₀` and nonempty `S` satisfies (4). Inside `S` there are `m` disjoint triples, each of
diameter at most four in `G[S]` (each inside a radius-two ball), with
`3m ≥ (1 - η)(|S| - 2|S|/(K+1))` (11) and `m ≥ |S|/12`. With one center per triple, there is a
binary matrix `A` with one row per triple, columns indexed by a set `B ⊆ S` of at most `η m`
sites, every nonzero entry within distance `r` of its row's center (hence within `r + 4` of
every site of the triple), in which every set of at most `⌊K/C⌋` rows is independent over
`ZMod 2`; in particular `dim (im A) ≤ |B| ≤ η m`. -/
theorem lemma4 (D : ℕ) (hD0 : 0 < D) {a η : ℝ} (ha : 0 < a) (hη0 : 0 < η) (hη : η < 1 / 4) :
    ∃ K₀ r C : ℕ, 1 ≤ C ∧ C ≤ K₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ D) → ∀ (K : ℕ) (S : Finset V), K₀ ≤ K → S.Nonempty →
        ExpandsInside G S a K →
        ∃ P : Finset (Finset V), Pack.IsPacking (restrict G S) S P ∧
          (1 - η) * ((#S : ℝ) - 2 * #S / (K + 1)) ≤ 3 * #P ∧ #S ≤ 12 * #P ∧
          ∃ cen : Finset V → V, (∀ t ∈ P, cen t ∈ t) ∧
          ∃ B ⊆ S, (#B : ℝ) ≤ η * #P ∧
          ∃ A : Matrix {t // t ∈ P} {b // b ∈ B} (ZMod 2),
            (∀ t b, A t b ≠ 0 → (b : V) ∈ ball (restrict G S) r {cen t}) ∧
            (∀ t b, A t b ≠ 0 → ∀ x ∈ t.1, (b : V) ∈ ball (restrict G S) (r + 4) {x}) ∧
            RowsIndependent (K / C) A ∧
            (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * #P := by
  obtain ⟨K₀, r, C, hC1, hCK, h⟩ := lemma4_forall_centers.{u} D hD0 ha hη0 hη
  refine ⟨K₀, r, C, hC1, hCK, ?_⟩
  intro V _ _ G _ hD K S hK hSne hS
  obtain ⟨P₀, hP₀, -, hcen⟩ := h G hD K S hK hS
  obtain ⟨x₀, -⟩ := hSne
  let cen : Finset V → V := fun t => if ht : t.Nonempty then ht.choose else x₀
  have hcenP₀ : ∀ t ∈ P₀, cen t ∈ t := by
    intro t ht
    have hne : t.Nonempty := card_pos.1 (by rw [hP₀.card_eq t ht]; norm_num)
    simp only [cen, dite_eq_left hne]
    exact hne.choose_spec
  obtain ⟨P, hPP₀, -, h11, h12, B, hBS, hBη, A, hA, hind⟩ := hcen cen hcenP₀
  have hP : Pack.IsPacking (restrict G S) S P :=
    ⟨fun t ht => hP₀.card_eq t (hPP₀ ht), fun t ht => hP₀.subset t (hPP₀ ht),
      fun t ht => hP₀.near t (hPP₀ ht), hP₀.disjoint.subset (by exact_mod_cast hPP₀)⟩
  refine ⟨P, hP, h11, h12, cen, fun t ht => hcenP₀ t (hPP₀ ht), B, hBS, hBη, A, hA, ?_, hind, ?_⟩
  · intro t b hb x hx
    have hcx : cen t.1 ∈ ball (restrict G S) 4 {x} :=
      hP.diam_le_four t.2 hx (hcenP₀ t.1 (hPP₀ t.2))
    exact mem_ball_ball hcx (hA t b hb)
  · have hrank := finrank_range_le A
    rw [Fintype.card_coe] at hrank
    have : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ #B := by
      exact_mod_cast hrank
    exact this.trans hBη

end Main

section Examples

/-- Non-vacuity of the packing: the cycle on seven vertices (connected, so its only component
has more than `K = 6` sites) has a packing by at least two triples of diameter at most four. -/
example : ∃ P : Finset (Finset (Fin 7)), Pack.IsPacking (SimpleGraph.cycleGraph 7) univ P ∧
    2 ≤ #P := by
  have hconn : (SimpleGraph.cycleGraph 7).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := 6)
  have hres : restrict (SimpleGraph.cycleGraph 7) univ = SimpleGraph.cycleGraph 7 := by
    ext u w
    simp [restrict_adj]
  have hcomp : ∀ x ∈ (univ : Finset (Fin 7)),
      6 < #(Pack.comp (SimpleGraph.cycleGraph 7) univ x) := by
    intro x _
    have : Pack.comp (SimpleGraph.cycleGraph 7) univ x = univ := by
      ext y
      rw [Pack.mem_comp, hres]
      exact ⟨fun _ => mem_univ y, fun _ => ⟨mem_univ y, hconn.preconnected x y⟩⟩
    rw [this, card_univ, Fintype.card_fin]
    norm_num
  obtain ⟨P, hP, h⟩ := Pack.exists_packing hcomp
  refine ⟨P, hP, ?_⟩
  have hsum := hP.card_sdiff_add
  rw [card_univ, Fintype.card_fin] at hsum h
  omega

end Examples

end Cap
end Irrev
