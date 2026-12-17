import IrrevPeelCut
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Monotone

/-!
# The common geometric quantity `θ`, eqs. (4)–(6) of `capacity.tex`

Section "The common geometric quantity" of "How much irreversibility can local observations
miss?" (`capacity.tex`, PR 126).

## Definitions (shared by all parts of the formalization of Theorem 1)
* `LocallyExpanding G a K S`: the constraint of (4). Every `F ⊆ S` with `1 ≤ |F| ≤ K` has at
  least `a|F|` edges to `S \ F` (edges of the induced subgraph `G[S]`; counted with
  `Peel.edgesBetween`, ordered pairs `(u, w) ∈ F × (S \ F)` with `G.Adj u w`, which is the number
  of such edges since `F` and `S \ F` are disjoint, `edgesBetween_eq_card_edges`). The empty set
  is allowed.
* `maxCore G a K` is the largest `|S|` over such `S`, and `sAK G a K = maxCore G a K / n` is
  `s_{a,K}(G)` of (4) (`n = Fintype.card V`; for `n = 0` the value is `0`).
* For a family of finite graphs `G : ∀ i, SimpleGraph (V i)` indexed by `ι`:
  `supSAK G a K = sup_{i} s_{a,K}(G i)`, `thetaInner G a = inf_K supSAK G a K`, which is the inner
  limit `lim_{K → ∞}` (`tendsto_supSAK`), and `theta G = sup_{a > 0} thetaInner G a`, which is the
  outer limit `lim_{a ↓ 0}` (`tendsto_thetaInner`): this is `θ(𝒢)` of (5).
* `LimitConvention f L`: convention (6), `L = sup_R lim_k f R k` with `f R k = sup_G F_{R,k}(G)`;
  `convBar f = sup_R inf_k f R k` is its value when `k ↦ f R k` is nonincreasing
  (`limitConvention_convBar`), and the value is unique (`LimitConvention.unique`).

The maximum degree bound `D` of the paper plays no role in these definitions; it is a hypothesis
of the results that need it (`∀ i v, (G i).degree v ≤ D`).

## Monotonicity and existence of the limits in (5)
* `sAK_anti_K`, `sAK_anti_a`: `s_{a,K}` is nonincreasing in `K` and in `a`.
* `supSAK_anti_K`: the inner limit decreases; `thetaInner_anti`: the outer one increases as `a`
  decreases.
* `tendsto_supSAK`: `lim_{K → ∞} sup_G s_{a,K}(G)` exists and equals `thetaInner G a`.
* `tendsto_thetaInner`: `lim_{a ↓ 0} thetaInner G a` exists and equals `theta G`.
* `0 ≤ theta G ≤ 1`.
-/

namespace Irrev
namespace Cap

open Finset Filter Topology
open Irrev.Peel (edgesBetween)

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The constraint of (4): every `F ⊆ S` with `1 ≤ |F| ≤ K` has at least `a|F|` edges of `G`
going to `S \ F` (the boundary of `F` inside the induced subgraph `G[S]`). -/
def LocallyExpanding (a : ℝ) (K : ℕ) (S : Finset V) : Prop :=
  ∀ F ⊆ S, 1 ≤ #F → #F ≤ K → a * #F ≤ (edgesBetween G F (S \ F) : ℝ)

/-- The largest size of a set satisfying the constraint of (4). -/
noncomputable def maxCore (a : ℝ) (K : ℕ) : ℕ := by
  classical exact ((univ : Finset (Finset V)).filter (LocallyExpanding G a K)).sup card

/-- **Eq. (4)**: `s_{a,K}(G) = max { |S|/n : S ⊆ V satisfies the constraint of (4) }`. -/
noncomputable def sAK (a : ℝ) (K : ℕ) : ℝ := (maxCore G a K : ℝ) / Fintype.card V

variable {G}

/-- For disjoint `F` and `T`, `edgesBetween G F T` is the number of edges of `G` joining `F`
to `T`. -/
theorem edgesBetween_eq_card_edges {F T : Finset V} (h : Disjoint F T) :
    edgesBetween G F T =
      #(G.edgeFinset.filter (fun e => ∃ u ∈ F, ∃ w ∈ T, e = s(u, w))) := by
  unfold edgesBetween
  refine card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, w⟩ hp
    rw [mem_filter, mem_product] at hp
    rw [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hp.2, u, hp.1.1, w, hp.1.2, rfl⟩
  · rintro ⟨u, w⟩ hp ⟨u', w'⟩ hp' heq
    rw [mem_filter, mem_product] at hp hp'
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, -⟩
    · simp only at h1 h2
      rw [h1, h2]
    · simp only at h1
      have hu : u ∈ T := by rw [h1]; exact hp'.1.2
      exact absurd hu (disjoint_left.1 h hp.1.1)
  · intro e he
    rw [mem_filter] at he
    obtain ⟨he, u, hu, w, hw, rfl⟩ := he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact ⟨(u, w), by rw [mem_filter, mem_product]; exact ⟨⟨hu, hw⟩, he⟩, rfl⟩

omit [Fintype V] in
theorem locallyExpanding_empty (a : ℝ) (K : ℕ) : LocallyExpanding G a K ∅ := by
  intro F hF h1
  rw [subset_empty.1 hF, card_empty] at h1
  omega

omit [Fintype V] in
theorem LocallyExpanding.mono_K {a : ℝ} {K K' : ℕ} {S : Finset V} (h : LocallyExpanding G a K S)
    (hK : K' ≤ K) : LocallyExpanding G a K' S :=
  fun F hF h1 hFK => h F hF h1 (hFK.trans hK)

omit [Fintype V] in
theorem LocallyExpanding.mono_a {a a' : ℝ} {K : ℕ} {S : Finset V} (h : LocallyExpanding G a K S)
    (ha : a' ≤ a) : LocallyExpanding G a' K S :=
  fun F hF h1 hFK => (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (h F hF h1 hFK)

/-- A nonempty set satisfying (4) has more than `K` sites (take `F = S`). -/
theorem LocallyExpanding.lt_card {a : ℝ} {K : ℕ} {S : Finset V} (ha : 0 < a)
    (h : LocallyExpanding G a K S) (hne : S.Nonempty) : K < #S := by
  by_contra hle
  push Not at hle
  have h1 : 1 ≤ #S := card_pos.2 hne
  have := h S subset_rfl h1 hle
  have h0 : edgesBetween G S (S \ S) = 0 := by simp [edgesBetween]
  rw [h0, Nat.cast_zero] at this
  have : (0 : ℝ) < a * #S := mul_pos ha (by exact_mod_cast h1)
  linarith

theorem LocallyExpanding.eq_empty {a : ℝ} {K : ℕ} {S : Finset V} (ha : 0 < a)
    (h : LocallyExpanding G a K S) (hS : #S ≤ K) : S = ∅ := by
  by_contra hne
  exact absurd hS (not_le.2 (h.lt_card ha (nonempty_iff_ne_empty.2 hne)))

theorem card_le_maxCore {a : ℝ} {K : ℕ} {S : Finset V} (h : LocallyExpanding G a K S) :
    #S ≤ maxCore G a K := by
  classical
  unfold maxCore
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

theorem exists_maxCore (a : ℝ) (K : ℕ) :
    ∃ S : Finset V, LocallyExpanding G a K S ∧ #S = maxCore G a K := by
  classical
  have hne : ((univ : Finset (Finset V)).filter (LocallyExpanding G a K)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, locallyExpanding_empty a K⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_mem_eq_sup _ hne card
  refine ⟨S, (mem_filter.1 hS).2, ?_⟩
  unfold maxCore
  convert hmax.symm

theorem maxCore_le_card (a : ℝ) (K : ℕ) : maxCore G a K ≤ Fintype.card V := by
  obtain ⟨S, -, hS⟩ := exists_maxCore (G := G) a K
  rw [← hS]
  exact card_le_univ S

theorem maxCore_anti_K {a : ℝ} {K K' : ℕ} (hK : K ≤ K') : maxCore G a K' ≤ maxCore G a K := by
  obtain ⟨S, hS, hcard⟩ := exists_maxCore (G := G) a K'
  rw [← hcard]
  exact card_le_maxCore (hS.mono_K hK)

theorem maxCore_anti_a {a a' : ℝ} {K : ℕ} (ha : a ≤ a') : maxCore G a' K ≤ maxCore G a K := by
  obtain ⟨S, hS, hcard⟩ := exists_maxCore (G := G) a' K
  rw [← hcard]
  exact card_le_maxCore (hS.mono_a ha)

theorem sAK_nonneg (a : ℝ) (K : ℕ) : 0 ≤ sAK G a K := by
  unfold sAK; positivity

theorem sAK_le_one (a : ℝ) (K : ℕ) : sAK G a K ≤ 1 := by
  unfold sAK
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast maxCore_le_card a K

/-- `s_{a,K}(G)` is a maximum: it is attained by a set satisfying (4). -/
theorem exists_sAK (a : ℝ) (K : ℕ) :
    ∃ S : Finset V, LocallyExpanding G a K S ∧ sAK G a K = (#S : ℝ) / Fintype.card V := by
  obtain ⟨S, hS, hcard⟩ := exists_maxCore (G := G) a K
  exact ⟨S, hS, by rw [sAK, hcard]⟩

theorem div_le_sAK {a : ℝ} {K : ℕ} {S : Finset V} (h : LocallyExpanding G a K S) :
    (#S : ℝ) / Fintype.card V ≤ sAK G a K := by
  unfold sAK
  gcongr
  exact_mod_cast card_le_maxCore h

/-- `|S| ≤ n s_{a,K}(G)` for every `S` satisfying (4). -/
theorem card_le_mul_sAK {a : ℝ} {K : ℕ} {S : Finset V} (h : LocallyExpanding G a K S) :
    (#S : ℝ) ≤ Fintype.card V * sAK G a K := by
  unfold sAK
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : S = ∅ := by
      rw [← card_eq_zero]
      exact Nat.eq_zero_of_le_zero (h0 ▸ card_le_univ S)
    simp [this, h0]
  · rw [mul_div_cancel₀ _ (by exact_mod_cast hpos.ne')]
    exact_mod_cast card_le_maxCore h

theorem sAK_anti_K (a : ℝ) {K K' : ℕ} (hK : K ≤ K') : sAK G a K' ≤ sAK G a K := by
  unfold sAK
  gcongr
  exact_mod_cast maxCore_anti_K hK

theorem sAK_anti_a {a a' : ℝ} (ha : a ≤ a') (K : ℕ) : sAK G a' K ≤ sAK G a K := by
  unfold sAK
  gcongr
  exact_mod_cast maxCore_anti_a ha

/-- A fixed finite graph has `s_{a,K} = 0` as soon as `K ≥ n` (and `a > 0`). -/
theorem sAK_eq_zero {a : ℝ} {K : ℕ} (ha : 0 < a) (hK : Fintype.card V ≤ K) : sAK G a K = 0 := by
  obtain ⟨S, hS, heq⟩ := exists_sAK (G := G) a K
  rw [heq, hS.eq_empty ha ((card_le_univ S).trans hK), card_empty, Nat.cast_zero, zero_div]

end Graph

section Family

variable {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]

/-- `sup_{G ∈ 𝒢} s_{a,K}(G)` for a family of finite graphs indexed by `ι`. -/
noncomputable def supSAK (a : ℝ) (K : ℕ) : ℝ := ⨆ i, sAK (G i) a K

/-- The inner limit of (5), `lim_{K → ∞} sup_{G ∈ 𝒢} s_{a,K}(G)`, defined as the infimum over `K`
(equal to the limit by `tendsto_supSAK`). -/
noncomputable def thetaInner (a : ℝ) : ℝ := ⨅ K : ℕ, supSAK G a K

/-- **Eq. (5)**: `θ(𝒢) = lim_{a ↓ 0} lim_{K → ∞} sup_{G ∈ 𝒢} s_{a,K}(G)`, defined as the supremum
over `a > 0` of the inner limit (equal to the limit by `tendsto_thetaInner`). -/
noncomputable def theta : ℝ := sSup (thetaInner G '' Set.Ioi 0)

variable {G}

theorem bddAbove_sAK (a : ℝ) (K : ℕ) : BddAbove (Set.range fun i => sAK (G i) a K) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact sAK_le_one a K⟩

theorem supSAK_nonneg (a : ℝ) (K : ℕ) : 0 ≤ supSAK G a K :=
  Real.iSup_nonneg fun _ => sAK_nonneg a K

theorem supSAK_le_one (a : ℝ) (K : ℕ) : supSAK G a K ≤ 1 :=
  Real.iSup_le (fun _ => sAK_le_one a K) zero_le_one

theorem le_supSAK (a : ℝ) (K : ℕ) (i : ι) : sAK (G i) a K ≤ supSAK G a K :=
  le_ciSup (bddAbove_sAK a K) i

theorem supSAK_le {a c : ℝ} {K : ℕ} (hc : 0 ≤ c) (h : ∀ i, sAK (G i) a K ≤ c) :
    supSAK G a K ≤ c :=
  Real.iSup_le h hc

/-- The inner limit of (5) decreases: `sup_G s_{a,K}(G)` is nonincreasing in `K`. -/
theorem supSAK_anti_K (a : ℝ) : Antitone (supSAK G a) := fun _ _ hK =>
  supSAK_le (supSAK_nonneg _ _) fun i => (sAK_anti_K a hK).trans (le_supSAK a _ i)

theorem supSAK_anti_a {a a' : ℝ} (ha : a ≤ a') (K : ℕ) : supSAK G a' K ≤ supSAK G a K :=
  supSAK_le (supSAK_nonneg _ _) fun i => (sAK_anti_a ha K).trans (le_supSAK a K i)

theorem bddBelow_supSAK (a : ℝ) : BddBelow (Set.range (supSAK G a)) :=
  ⟨0, by rintro _ ⟨K, rfl⟩; exact supSAK_nonneg a K⟩

theorem thetaInner_nonneg (a : ℝ) : 0 ≤ thetaInner G a :=
  le_ciInf fun K => supSAK_nonneg a K

theorem thetaInner_le_supSAK (a : ℝ) (K : ℕ) : thetaInner G a ≤ supSAK G a K :=
  ciInf_le (bddBelow_supSAK a) K

theorem thetaInner_le_one (a : ℝ) : thetaInner G a ≤ 1 :=
  (thetaInner_le_supSAK a 0).trans (supSAK_le_one a 0)

/-- The inner limit of (5) exists: `sup_G s_{a,K}(G) → thetaInner G a` as `K → ∞`. -/
theorem tendsto_supSAK (a : ℝ) : Tendsto (supSAK G a) atTop (𝓝 (thetaInner G a)) :=
  tendsto_atTop_ciInf (supSAK_anti_K a) (bddBelow_supSAK a)

/-- The outer limit of (5) increases as `a` decreases. -/
theorem thetaInner_anti : Antitone (thetaInner G) := fun _ _ ha =>
  le_ciInf fun K => (thetaInner_le_supSAK _ K).trans (supSAK_anti_a ha K)

theorem bddAbove_thetaInner (s : Set ℝ) : BddAbove (thetaInner G '' s) :=
  ⟨1, by rintro _ ⟨a, -, rfl⟩; exact thetaInner_le_one a⟩

/-- The outer limit of (5) exists: `thetaInner G a → θ(𝒢)` as `a ↓ 0`. -/
theorem tendsto_thetaInner : Tendsto (thetaInner G) (𝓝[>] 0) (𝓝 (theta G)) :=
  thetaInner_anti.tendsto_nhdsGT 0

theorem thetaInner_le_theta {a : ℝ} (ha : 0 < a) : thetaInner G a ≤ theta G :=
  le_csSup (bddAbove_thetaInner _) ⟨a, ha, rfl⟩

theorem theta_le {c : ℝ} (h : ∀ a, 0 < a → thetaInner G a ≤ c) : theta G ≤ c :=
  csSup_le ((Set.nonempty_Ioi).image _) (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)

theorem theta_nonneg : 0 ≤ theta G :=
  (thetaInner_nonneg 1).trans (thetaInner_le_theta one_pos)

theorem theta_le_one : theta G ≤ 1 :=
  theta_le fun a _ => thetaInner_le_one a

/-- `θ(𝒢) ≤ c` as soon as every `a > 0` admits arbitrarily large `K` with
`sup_G s_{a,K}(G) ≤ c`. -/
theorem theta_le_of_forall {c : ℝ} (h : ∀ a, 0 < a → ∃ K, supSAK G a K ≤ c) : theta G ≤ c :=
  theta_le fun a ha => by
    obtain ⟨K, hK⟩ := h a ha
    exact (thetaInner_le_supSAK a K).trans hK

/-- `c ≤ θ(𝒢)` as soon as some `a > 0` has `c ≤ sup_G s_{a,K}(G)` for every `K`. -/
theorem le_theta_of_forall {c : ℝ} {a : ℝ} (ha : 0 < a) (h : ∀ K, c ≤ supSAK G a K) :
    c ≤ theta G :=
  (le_ciInf h).trans (thetaInner_le_theta ha)

end Family

section Convention

/-- **Convention (6)**: `L = sup_{R < ∞} lim_{k → ∞} f R k`, where `f R k` stands for the worst
case `sup_{G ∈ 𝒢} F_{R,k}(G)` of a quantity `F` at radius `R` and width `k`. The inner limits are
required to exist and `L` is the least upper bound of their values over all radii `R ∈ ℕ`. -/
def LimitConvention (f : ℕ → ℕ → ℝ) (L : ℝ) : Prop :=
  ∃ l : ℕ → ℝ, (∀ R, Tendsto (f R) atTop (𝓝 (l R))) ∧ IsLUB (Set.range l) L

/-- The worst case over a family, `sup_{G ∈ 𝒢} F(G)`. -/
noncomputable def familySup {ι : Type*} (F : ι → ℝ) : ℝ := ⨆ i, F i

/-- The value `sup_R inf_k f R k` of convention (6) for quantities nonincreasing in `k`. -/
noncomputable def convBar (f : ℕ → ℕ → ℝ) : ℝ := ⨆ R, ⨅ k, f R k

theorem LimitConvention.unique {f : ℕ → ℕ → ℝ} {L L' : ℝ} (h : LimitConvention f L)
    (h' : LimitConvention f L') : L = L' := by
  obtain ⟨l, hl, hL⟩ := h
  obtain ⟨l', hl', hL'⟩ := h'
  have : l = l' := funext fun R => tendsto_nhds_unique (hl R) (hl' R)
  subst this
  exact hL.unique hL'

/-- For quantities nonincreasing in `k` and bounded, convention (6) is `convBar`. -/
theorem limitConvention_convBar {f : ℕ → ℕ → ℝ} (hanti : ∀ R, Antitone (f R))
    (hbdd : ∀ R, BddBelow (Set.range (f R))) (hup : BddAbove (Set.range fun R => ⨅ k, f R k)) :
    LimitConvention f (convBar f) :=
  ⟨fun R => ⨅ k, f R k, fun R => tendsto_atTop_ciInf (hanti R) (hbdd R),
    isLUB_ciSup hup⟩

theorem LimitConvention.eq_convBar {f : ℕ → ℕ → ℝ} {L : ℝ} (h : LimitConvention f L)
    (hanti : ∀ R, Antitone (f R)) (hbdd : ∀ R, BddBelow (Set.range (f R)))
    (hup : BddAbove (Set.range fun R => ⨅ k, f R k)) : L = convBar f :=
  h.unique (limitConvention_convBar hanti hbdd hup)

end Convention

end Cap
end Irrev
