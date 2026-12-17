import IrrevPeelCut
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Growth in the expanding region, centers and random sources

Sections "Finding a region that expands" (paragraph "Placing triples and random sources") and the
first step of the proof of Lemma 5 in `arrow.tex` (PR 126). Throughout, `Γ = restrict G H` is the
induced subgraph on the region `H` of eq. (12) and balls use distances in `H`.

* `Expansion12.card_ball_ge`: if `|B_j(S)| ≤ K` then `|B_j(S)| ≥ (1+γ)^j |S|`;
  `Expansion12.card_ball_succ_ge`: if `|B_j(S)| ≤ K` then all `j+1` growth steps apply.
* `Expansion12.min_le_card_ball`: for `γ > 0`, `|B_j(S)| ≥ min(|S| + j, K + 1)`; hence radius-two
  balls have three sites when `K ≥ 2` and radius-`s` balls have `s + 1` sites when `K ≥ s`.
* `centers_spec`, `sources_spec`: the properties of a maximal `4`-separated set `A` of centers
  and of a maximal `2s`-separated set `B` of sources, `s = 8 v_4`.
* `RegionData` bundles the output of the section; `exists_regionData` constructs it from the cut
  hypothesis `a_K(G) ≥ a`; `RegionData.covering` is the covering estimate of Lemma 5,
  `|B ∩ B_r(S)| ≥ (1+γ)^j / v_{2s} · |S|` for `r = 2s + j` and `|S| ≤ ⌊K / v_j⌋`.
-/

namespace Irrev
namespace Peel

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {K : ℕ} {γ : ℝ}

section Growth

/-- **Iterated growth.** If `S ⊆ H` and `|B_j(S)| ≤ K`, all `j` growth steps of (12) apply:
`|B_j(S)| ≥ (1+γ)^j |S|`. -/
theorem Expansion12.card_ball_ge (hexp : Expansion12 G H K γ) (hγ : 0 ≤ γ) {S : Finset V}
    (hS : S ⊆ H) (j : ℕ) (hj : #(ball (restrict G H) j S) ≤ K) :
    (1 + γ) ^ j * #S ≤ #(ball (restrict G H) j S) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjK : #(ball (restrict G H) j S) ≤ K :=
      (card_le_card (ball_mono_radius (Nat.le_succ j) S)).trans hj
    have h1 := hexp _ (ball_restrict_subset hS j) hjK
    rw [← ball_add, add_comm 1 j] at h1
    calc (1 + γ) ^ (j + 1) * #S = (1 + γ) * ((1 + γ) ^ j * #S) := by ring
      _ ≤ (1 + γ) * #(ball (restrict G H) j S) :=
          mul_le_mul_of_nonneg_left (ih hjK) (by linarith)
      _ ≤ #(ball (restrict G H) (j + 1) S) := h1

/-- If `|B_j(S)| ≤ K` then `|B_{j+1}(S)| ≥ (1+γ)^{j+1} |S|`. -/
theorem Expansion12.card_ball_succ_ge (hexp : Expansion12 G H K γ) (hγ : 0 ≤ γ) {S : Finset V}
    (hS : S ⊆ H) (j : ℕ) (hj : #(ball (restrict G H) j S) ≤ K) :
    (1 + γ) ^ (j + 1) * #S ≤ #(ball (restrict G H) (j + 1) S) := by
  have h1 := hexp _ (ball_restrict_subset hS j) hj
  rw [← ball_add, add_comm 1 j] at h1
  calc (1 + γ) ^ (j + 1) * #S = (1 + γ) * ((1 + γ) ^ j * #S) := by ring
    _ ≤ (1 + γ) * #(ball (restrict G H) j S) :=
        mul_le_mul_of_nonneg_left (hexp.card_ball_ge hγ hS j hj) (by linarith)
    _ ≤ #(ball (restrict G H) (j + 1) S) := h1

/-- Strict growth of nonempty small sets when `γ > 0`. -/
theorem Expansion12.card_lt_card_ball_one (hexp : Expansion12 G H K γ) (hγ : 0 < γ)
    {S : Finset V} (hS : S ⊆ H) (hne : S.Nonempty) (hSK : #S ≤ K) :
    #S < #(ball (restrict G H) 1 S) := by
  have h := hexp S hS hSK
  have hpos : (0 : ℝ) < #S := by exact_mod_cast hne.card_pos
  have : (#S : ℝ) < #(ball (restrict G H) 1 S) := by nlinarith
  exact_mod_cast this

/-- `|B_j(S)| ≥ min(|S| + j, K + 1)` for nonempty `S ⊆ H` when `γ > 0`. -/
theorem Expansion12.min_le_card_ball (hexp : Expansion12 G H K γ) (hγ : 0 < γ) {S : Finset V}
    (hS : S ⊆ H) (hne : S.Nonempty) (j : ℕ) :
    min (#S + j) (K + 1) ≤ #(ball (restrict G H) j S) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmono : #(ball (restrict G H) j S) ≤ #(ball (restrict G H) (j + 1) S) :=
      card_le_card (ball_mono_radius (Nat.le_succ j) S)
    by_cases hjK : #(ball (restrict G H) j S) ≤ K
    · have hlt := hexp.card_lt_card_ball_one hγ (ball_restrict_subset hS j)
        (hne.mono (subset_ball j S)) hjK
      rw [← ball_add, add_comm 1 j] at hlt
      omega
    · omega

/-- Radius-two balls around points of `H` contain three distinct sites when `K ≥ 2`. -/
theorem Expansion12.three_le_card_ball_two (hexp : Expansion12 G H K γ) (hγ : 0 < γ)
    (hK : 2 ≤ K) {v : V} (hv : v ∈ H) : 3 ≤ #(ball (restrict G H) 2 {v}) := by
  have := hexp.min_le_card_ball hγ (singleton_subset_iff.2 hv) (singleton_nonempty v) 2
  rw [card_singleton] at this
  omega

/-- Radius-`s` balls around points of `H` contain at least `s + 1` sites when `K ≥ s`. -/
theorem Expansion12.succ_le_card_ball (hexp : Expansion12 G H K γ) (hγ : 0 < γ) {s : ℕ}
    (hs : s ≤ K) {v : V} (hv : v ∈ H) : s + 1 ≤ #(ball (restrict G H) s {v}) := by
  have := hexp.min_le_card_ball hγ (singleton_subset_iff.2 hv) (singleton_nonempty v) s
  rw [card_singleton] at this
  omega

/-- The components of `G[H]` have more than `K` vertices (from growth, when `γ > 0`). -/
theorem Expansion12.lt_card_component (hexp : Expansion12 G H K γ) (hγ : 0 < γ) {v : V}
    (hv : v ∈ H) : K < #(univ.filter ((restrict G H).Reachable v)) := by
  have h1 := hexp.succ_le_card_ball hγ le_rfl hv
  have h2 : ball (restrict G H) K {v} ⊆ univ.filter ((restrict G H).Reachable v) := by
    intro w hw
    rw [mem_filter]
    exact ⟨mem_univ w, reachable_of_mem_ball hw⟩
  have := card_le_card h2
  omega

end Growth

section Placement

/-- The size bound `|B_j(S)| ≤ v_j |S|` in the region. -/
theorem card_ball_restrict_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (j : ℕ) (S : Finset V) :
    #(ball (restrict G H) j S) ≤ (D + 1) ^ j * #S :=
  card_ball_le (fun v => degree_restrict_le hD v) j S

/-- **Centers.** A `4`-separated set `A ⊆ H` whose radius-four balls cover `H` (e.g. a maximal one,
`exists_maximal_separated`) has `|H| ≤ v_4 |A|`, disjoint radius-two balls, and three distinct
sites in each radius-two ball when `K ≥ 2`. -/
theorem centers_spec {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (hexp : Expansion12 G H K γ)
    (hγ : 0 < γ) (hK : 2 ≤ K) {A : Finset V} (hAH : A ⊆ H)
    (hsep : Separated (restrict G H) 4 A) (hcov : H ⊆ ball (restrict G H) 4 A) :
    #H ≤ (D + 1) ^ 4 * #A ∧
      (A : Set V).PairwiseDisjoint (fun c => ball (restrict G H) 2 {c}) ∧
      ∀ c ∈ A, ∃ x ∈ ball (restrict G H) 2 {c}, ∃ y ∈ ball (restrict G H) 2 {c},
        ∃ z ∈ ball (restrict G H) 2 {c}, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨(card_le_card hcov).trans (card_ball_restrict_le hD 4 A), ?_, ?_⟩
  · exact Separated.pairwiseDisjoint (t := 2) hsep
  · intro c hc
    have := hexp.three_le_card_ball_two hγ hK (hAH hc)
    exact two_lt_card.1 (by omega)

/-- **Sources.** Let `K ≥ s` and let `B ⊆ H` be `2s`-separated with radius-`2s` balls covering `H`
(e.g. maximal). Then the radius-`s` balls of `B` are disjoint with at least `s + 1` sites each,
`|B| (s + 1) ≤ |H|`, and `B_{2s}(B) = H`. -/
theorem sources_spec (hexp : Expansion12 G H K γ) (hγ : 0 < γ) {s : ℕ} (hsK : s ≤ K)
    {B : Finset V} (hBH : B ⊆ H) (hsep : Separated (restrict G H) (2 * s) B)
    (hcov : H ⊆ ball (restrict G H) (2 * s) B) :
    (B : Set V).PairwiseDisjoint (fun b => ball (restrict G H) s {b}) ∧
      (∀ b ∈ B, s + 1 ≤ #(ball (restrict G H) s {b})) ∧
      #B * (s + 1) ≤ #H ∧ ball (restrict G H) (2 * s) B = H := by
  have hball : ∀ b ∈ B, s + 1 ≤ #(ball (restrict G H) s {b}) :=
    fun b hb => hexp.succ_le_card_ball hγ hsK (hBH hb)
  refine ⟨hsep.pairwiseDisjoint, hball, ?_, ?_⟩
  · calc #B * (s + 1) = ∑ _b ∈ B, (s + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ B, #(ball (restrict G H) s {b}) := sum_le_sum hball
      _ = #(ball (restrict G H) s B) := hsep.sum_card_ball
      _ ≤ #H := card_le_card (ball_restrict_subset hBH s)
  · exact Subset.antisymm (ball_restrict_subset hBH _) hcov

/-- `|B| (8 v + 1) ≤ |H| ≤ v |A|` with `v > 0` gives `8 |B| ≤ |A|` (the paper's `|B| ≤ M/8`). -/
theorem eight_mul_le_of_card {v b h m : ℕ} (hv : 0 < v) (hb : b * (8 * v + 1) ≤ h)
    (hm : h ≤ v * m) : 8 * b ≤ m := by
  have : v * (8 * b) ≤ v * m := by nlinarith
  exact Nat.le_of_mul_le_mul_left this hv

/-- The paper's form `|B| ≤ |H|/(s+1) ≤ M/8` with `s = 8 v_4`, `M = |A|`, from
`|B|(s+1) ≤ |H| ≤ v_4 M`. -/
theorem card_sources_le_div {v b h m : ℕ} (hv : 0 < v) (hb : b * (8 * v + 1) ≤ h)
    (hm : h ≤ v * m) :
    (b : ℝ) ≤ h / (8 * v + 1 : ℕ) ∧ (h : ℝ) / (8 * v + 1 : ℕ) ≤ m / 8 := by
  have hpos : (0 : ℝ) < (8 * v + 1 : ℕ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]; exact_mod_cast hb
  · rw [div_le_div_iff₀ hpos (by norm_num)]
    have hmR : (h : ℝ) ≤ v * m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    push_cast
    nlinarith

end Placement

section Covering

/-- **Covering step of Lemma 5.** If the radius-`2s` balls of `B` cover `H`, then for `S ⊆ H` every
vertex of `B_j(S)` lies in the radius-`2s` ball of a source within distance `r = 2s + j` of `S`. -/
theorem ball_subset_ball_sources {s j : ℕ} {B S : Finset V}
    (hcov : H ⊆ ball (restrict G H) (2 * s) B) (hS : S ⊆ H) :
    ball (restrict G H) j S ⊆ ball (restrict G H) (2 * s) (B ∩ ball (restrict G H) (2 * s + j) S) := by
  intro x hx
  have hxH := ball_restrict_subset hS j hx
  have hxB := hcov hxH
  rw [ball_eq_biUnion, mem_biUnion] at hxB
  obtain ⟨b, hb, hxb⟩ := hxB
  have hbx : b ∈ ball (restrict G H) (2 * s) {x} := mem_ball_singleton_comm.1 hxb
  have hbS : b ∈ ball (restrict G H) (2 * s + j) S := mem_ball_ball hx hbx
  exact mem_ball_of_mem_ball_singleton (mem_inter.2 ⟨hb, hbS⟩) hxb

/-- **Covering estimate of Lemma 5**, multiplicative form:
`(1+γ)^j |S| ≤ v_{2s} |B ∩ B_r(S)|` with `r = 2s + j`, for `S ⊆ H` with `|B_j(S)| ≤ K`. -/
theorem covering_estimate {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (hexp : Expansion12 G H K γ)
    (hγ : 0 ≤ γ) {s j : ℕ} {B S : Finset V} (hcov : H ⊆ ball (restrict G H) (2 * s) B)
    (hS : S ⊆ H) (hj : #(ball (restrict G H) j S) ≤ K) :
    (1 + γ) ^ j * #S ≤ ((D + 1) ^ (2 * s) : ℕ) * (#(B ∩ ball (restrict G H) (2 * s + j) S) : ℝ) := by
  have h1 := hexp.card_ball_ge hγ hS j hj
  have h2 : #(ball (restrict G H) j S) ≤ (D + 1) ^ (2 * s) * #(B ∩ ball (restrict G H) (2 * s + j) S) :=
    (card_le_card (ball_subset_ball_sources hcov hS)).trans (card_ball_restrict_le hD _ _)
  have h2R : (#(ball (restrict G H) j S) : ℝ) ≤
      ((D + 1) ^ (2 * s) : ℕ) * (#(B ∩ ball (restrict G H) (2 * s + j) S) : ℝ) := by
    exact_mod_cast h2
  linarith

/-- `|S| ≤ ⌊K / v_j⌋` implies `|B_j(S)| ≤ v_j |S| ≤ K`. -/
theorem card_ball_le_of_le_div {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {j : ℕ} {S : Finset V}
    (hS : #S ≤ K / (D + 1) ^ j) : #(ball (restrict G H) j S) ≤ K :=
  (card_ball_restrict_le hD j S).trans ((Nat.le_div_iff_mul_le (by positivity)).1 hS |>.trans'
    (by rw [mul_comm]))

/-- **Covering estimate of Lemma 5**, in the paper's form: for `S ⊆ H` with `|S| ≤ k = ⌊K/v_j⌋`
and `r = 2s + j`, `|B ∩ B_r(S)| ≥ ((1+γ)^j / v_{2s}) |S|`. -/
theorem covering_estimate_div {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (hexp : Expansion12 G H K γ)
    (hγ : 0 ≤ γ) {s j : ℕ} {B S : Finset V} (hcov : H ⊆ ball (restrict G H) (2 * s) B)
    (hS : S ⊆ H) (hSk : #S ≤ K / (D + 1) ^ j) :
    (1 + γ) ^ j / ((D + 1) ^ (2 * s) : ℕ) * #S ≤ #(B ∩ ball (restrict G H) (2 * s + j) S) := by
  have h := covering_estimate hD hexp hγ hcov hS (card_ball_le_of_le_div hD hSk)
  have hpos : (0 : ℝ) < ((D + 1) ^ (2 * s) : ℕ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

end Covering

end Peel
end Irrev

namespace Irrev
namespace Peel

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

section Region

/-- **Output of the section "Finding a region that expands"** of `arrow.tex`, the interface for
Lemma 5. Balls are taken in `restrict G H`, the induced subgraph on the region `H`; `v_j = (D+1)^j`
and the source radius is `s = 8 v_4`.
* `H` satisfies eq. (12) with `γ = a/(2D)`, `|H| ≥ a n / D`, components of size `> K`;
* `A ⊆ H` (the centers, `M = |A|`) is `4`-separated, its radius-four balls cover `H`, so
  `|H| ≤ v_4 M`; its radius-two balls are disjoint and contain three distinct sites;
* `B ⊆ H` (the sources) is `2s`-separated with `B_{2s}(B) = H`, disjoint radius-`s` balls of at
  least `s + 1` sites, so `|B|(s+1) ≤ |H|` and `8|B| ≤ M`. -/
structure RegionData (G : SimpleGraph V) [DecidableRel G.Adj] (D K : ℕ) (a : ℝ)
    (H A B : Finset V) : Prop where
  card_region : a * Fintype.card V ≤ D * #H
  expansion : Expansion12 G H K (a / (2 * D))
  component : ∀ v ∈ H, K < #(univ.filter ((restrict G H).Reachable v))
  centers_subset : A ⊆ H
  centers_separated : Separated (restrict G H) 4 A
  centers_cover : ball (restrict G H) 4 A = H
  card_region_le : #H ≤ (D + 1) ^ 4 * #A
  centers_disjoint : (A : Set V).PairwiseDisjoint (fun c => ball (restrict G H) 2 {c})
  centers_triple : ∀ c ∈ A, ∃ x ∈ ball (restrict G H) 2 {c}, ∃ y ∈ ball (restrict G H) 2 {c},
    ∃ z ∈ ball (restrict G H) 2 {c}, x ≠ y ∧ x ≠ z ∧ y ≠ z
  sources_subset : B ⊆ H
  sources_separated : Separated (restrict G H) (2 * (8 * (D + 1) ^ 4)) B
  sources_cover : ball (restrict G H) (2 * (8 * (D + 1) ^ 4)) B = H
  sources_disjoint :
    (B : Set V).PairwiseDisjoint (fun b => ball (restrict G H) (8 * (D + 1) ^ 4) {b})
  sources_ball : ∀ b ∈ B, 8 * (D + 1) ^ 4 + 1 ≤ #(ball (restrict G H) (8 * (D + 1) ^ 4) {b})
  card_sources : #B * (8 * (D + 1) ^ 4 + 1) ≤ #H
  card_sources_le : 8 * #B ≤ #A

/-- **Finding a region that expands, with centers and sources.** Under the cut hypothesis
`a_K(G) ≥ a > 0`, maximum degree at most `D` (with `D ≥ 1`) and `K ≥ s = 8 (D+1)^4`, the region,
the centers and the sources of the paper exist. -/
theorem exists_regionData {D K : ℕ} {a : ℝ} (hD : ∀ v, G.degree v ≤ D) (hD0 : 0 < D)
    (ha : 0 < a) (hK : 8 * (D + 1) ^ 4 ≤ K) (hcut : CutHypothesis G K a) :
    ∃ H A B : Finset V, RegionData G D K a H A B := by
  have hv : 0 < (D + 1) ^ 4 := by positivity
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  obtain ⟨H, hcard, hexp, hcomp⟩ := exists_expanding_region hD hK1 ha hcut
  have hγ : 0 < a / (2 * D) := by
    have : (0 : ℝ) < D := by exact_mod_cast hD0
    positivity
  obtain ⟨A, hAH, hAsep, hAcov⟩ := exists_maximal_separated (Γ := restrict G H) 4 H
  obtain ⟨B, hBH, hBsep, hBcov⟩ :=
    exists_maximal_separated (Γ := restrict G H) (2 * (8 * (D + 1) ^ 4)) H
  obtain ⟨hHA, hAdisj, hAtri⟩ := centers_spec hD hexp hγ hK2 hAH hAsep hAcov
  obtain ⟨hBdisj, hBball, hBcard, hBcov'⟩ := sources_spec hexp hγ hK hBH hBsep hBcov
  exact ⟨H, A, B, hcard, hexp, hcomp, hAH, hAsep,
    Subset.antisymm (ball_restrict_subset hAH 4) hAcov, hHA, hAdisj, hAtri, hBH, hBsep, hBcov',
    hBdisj, hBball, hBcard, eight_mul_le_of_card hv hBcard hHA⟩

/-- **Covering estimate of Lemma 5** on the constructed region: for `S ⊆ H` (in the paper a set of
centers) with `|S| ≤ ⌊K / v_j⌋` and `r = 2s + j`, `s = 8 v_4`,
`|B ∩ B_r(S)| ≥ ((1+γ)^j / v_{2s}) |S|` with `γ = a/(2D)`. -/
theorem RegionData.covering {D K : ℕ} {a : ℝ} {H A B : Finset V} (h : RegionData G D K a H A B)
    (hD : ∀ v, G.degree v ≤ D) (ha : 0 ≤ a) {j : ℕ} {S : Finset V} (hS : S ⊆ H)
    (hSk : #S ≤ K / (D + 1) ^ j) :
    (1 + a / (2 * D)) ^ j / ((D + 1) ^ (2 * (8 * (D + 1) ^ 4)) : ℕ) * #S ≤
      #(B ∩ ball (restrict G H) (2 * (8 * (D + 1) ^ 4) + j) S) :=
  covering_estimate_div hD h.expansion (by positivity) h.sources_cover.ge hS hSk

/-- Ball sizes in the region: `|B_j(S)| ≤ v_j |S|`. -/
theorem RegionData.card_ball_le {D K : ℕ} {a : ℝ} {H A B : Finset V}
    (_h : RegionData G D K a H A B) (hD : ∀ v, G.degree v ≤ D) (j : ℕ) (S : Finset V) :
    #(ball (restrict G H) j S) ≤ (D + 1) ^ j * #S :=
  card_ball_restrict_le hD j S

end Region

section Examples

/-- With parts of size one every edge crosses, so `a_1(G) = |E|/n`. -/
theorem cutHypothesis_one {a : ℝ} (h : a * Fintype.card V ≤ #G.edgeFinset) :
    CutHypothesis G 1 a := by
  intro f hf
  have hinj : ∀ u w, f u = f w → u = w := by
    intro u w huw
    have := hf (f w)
    rw [card_le_one] at this
    exact this u (by simp [huw]) w (by simp)
  have : crossingEdges G f = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u w =>
      rw [crossingEdges_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => h.1, fun h => ⟨h, fun huw => G.loopless.irrefl u (hinj u w huw ▸ h)⟩⟩
  rw [this]
  exact h

/-- Non-vacuity of the cut hypothesis and of `exists_expanding_region`: the triangle has
`a_1 = 1`, degree `2`, and the theorem produces a nonempty region. -/
example : ∃ H : Finset (Fin 3), H.Nonempty ∧
    Expansion12 (⊤ : SimpleGraph (Fin 3)) H 1 (1 / (2 * 2)) := by
  have hcut : CutHypothesis (⊤ : SimpleGraph (Fin 3)) 1 1 := by
    apply cutHypothesis_one
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    norm_num [Fintype.card_fin]
  have hD : ∀ v, (⊤ : SimpleGraph (Fin 3)).degree v ≤ 2 := by
    intro v
    rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
  obtain ⟨H, hcard, hexp, -⟩ := exists_expanding_region hD le_rfl one_pos hcut
  refine ⟨H, ?_, by exact_mod_cast hexp⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  norm_num [Fintype.card_fin] at hcard

/-- A connected graph with more than `K` vertices satisfies the cut hypothesis with
`a = 1/(2K)`: every part of an admissible partition is a proper subset and has a boundary edge. -/
theorem cutHypothesis_of_connected (hconn : G.Connected) {K : ℕ} (hK : 0 < K)
    (hn : K < Fintype.card V) : CutHypothesis G K (1 / (2 * K)) := by
  intro f hf
  set P := univ.image f
  set X := (univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2)
  have h1 : Fintype.card V ≤ K * #P := by
    rw [← card_univ, card_eq_sum_card_image f univ]
    calc ∑ i ∈ P, #(univ.filter (fun v => f v = i)) ≤ ∑ _i ∈ P, K := sum_le_sum (fun i _ => hf i)
      _ = K * #P := by rw [sum_const, smul_eq_mul, mul_comm]
  have h2 : P ⊆ X.image (fun p => f p.1) := by
    intro i hi
    obtain ⟨u, -, rfl⟩ := mem_image.1 hi
    have hw : ∃ w, f w ≠ f u := by
      by_contra h
      push Not at h
      have hall : univ.filter (fun v => f v = f u) = univ := by ext v; simp [h v]
      have := hf (f u)
      rw [hall, card_univ] at this
      omega
    obtain ⟨w, hw⟩ := hw
    obtain ⟨p⟩ := hconn.preconnected u w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {v | f v = f u} (show f u = f u from rfl) hw
    have hd1' : f d.fst = f u := hd1
    have hd2' : f d.snd ≠ f u := hd2
    refine mem_image.2 ⟨(d.fst, d.snd), ?_, hd1'⟩
    simp only [X, mem_filter, mem_product, mem_univ, true_and]
    exact ⟨d.adj, hd1'.trans_ne (Ne.symm hd2')⟩
  have h3 : #P ≤ #X := (card_le_card h2).trans card_image_le
  have h4 := two_mul_card_crossingEdges (G := G) f
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hle : (Fintype.card V : ℝ) ≤ 2 * K * #(crossingEdges G f) := by
    have : Fintype.card V ≤ K * (2 * #(crossingEdges G f)) := by rw [h4]; nlinarith
    exact_mod_cast (by linarith [this] : Fintype.card V ≤ 2 * K * #(crossingEdges G f))
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hle

/-- Non-vacuity of `exists_regionData`: the cycle on `651` vertices (degree `2`, connected) with
`K = 648 = 8 (2+1)^4` and `a = 1/(2K)` satisfies all its hypotheses. -/
example : ∃ H A B : Finset (Fin 651),
    RegionData (SimpleGraph.cycleGraph 651) 2 648 (1 / (2 * 648)) H A B := by
  have hD : ∀ v, (SimpleGraph.cycleGraph 651).degree v ≤ 2 :=
    fun v => (SimpleGraph.cycleGraph_degree_three_le (n := 648) (v := v)).le
  have hcut := cutHypothesis_of_connected (G := SimpleGraph.cycleGraph 651)
    (SimpleGraph.connected_cycleGraph_add_one (n := 650)) (K := 648) (by norm_num) (by simp)
  exact exists_regionData hD (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast hcut)

end Examples

end Peel
end Irrev
