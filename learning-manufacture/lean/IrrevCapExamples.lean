import IrrevCapZero
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Examples: expanders, the tunable expander-plus-path family, paths and cycles

Section "Examples and the role of uniformity" of `capacity.tex` (PR 126), subsection
"A tunable example", and the endpoints "pure paths and pure expander families".

* `EdgeExpansion G a₀ m`: every `F` with `1 ≤ |F| ≤ m` has at least `a₀|F|` edges to `V \ F`
  (the paper's "edge expansion at least `a₀` for sets of size at most `m`").
* `theta_eq_one_of_smallSetExpansion`: if for every `K` some graph of the family is nonempty and
  has edge expansion `a₀ > 0` for sets of size at most `K`, then `θ = 1`.
  `theta_eq_one_of_expanders`: the paper's expander families (expansion `a₀` up to `n/2`, sizes
  unbounded) have `θ = 1`.
* `path_run_bound`: the run argument. In a graph containing a path `p 0, …, p (L-1)` whose sites
  have no neighbours in `S` other than their path neighbours and, for `p 0`, one extra vertex
  `x₀`, every `S` satisfying (4) with `aK > 1` contains at most `1/a` path sites.
* `joinPath E e₀ L`: the graph `E` and a path on `L` sites joined by one edge from `e₀` to the
  endpoint `0` of the path. `theta_joinPath`: **the tunable example**, `θ = u` when the `E_j`
  have edge expansion `a₀ > 0` up to `N_j/2`, `N_j → ∞` and `N_j/(N_j + L_j) → u`.
* `hyperfinite_pathGraph`: paths are hyperfinite, obtained from `θ = 0` and degree `≤ 2` through
  the geometric zero set (non-vacuity of `hyperfinite_of_theta_eq_zero`).
* `theta_pathGraph`, `theta_cycleGraph`: the families of all paths and of all cycles have
  `θ = 0` (for `aK > 1`, resp. `aK > 2`, the only set satisfying (4) is empty). Cycles are reduced
  to paths by a rotation (`LocallyExpanding.map`, invariance under graph isomorphisms) and
  `LocallyExpanding.congr` (only adjacency inside `S` matters).
* Non-vacuity: complete graphs satisfy the expansion hypothesis (`edgeExpansion_top`), so
  `theta_top = 1` and `theta_joinPath_top = 1/2` instantiate the hypotheses. Complete graphs have
  unbounded degree; bounded-degree expander families (Margulis, Pinsker) are not constructed here,
  and the statements above do not use a degree bound.
-/

namespace Irrev
namespace Cap

open Finset Filter Topology
open Irrev.Peel (edgesBetween)

section Expansion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edge expansion at least `a₀` for sets of size at most `m`: every `F` with `1 ≤ |F| ≤ m` has at
least `a₀|F|` edges to its complement. -/
def EdgeExpansion (a₀ : ℝ) (m : ℕ) : Prop :=
  ∀ F : Finset V, 1 ≤ #F → #F ≤ m → a₀ * #F ≤ (edgesBetween G F Fᶜ : ℝ)

variable {G}

theorem EdgeExpansion.mono {a₀ : ℝ} {m m' : ℕ} (h : EdgeExpansion G a₀ m) (hm : m' ≤ m) :
    EdgeExpansion G a₀ m' :=
  fun F h1 hF => h F h1 (hF.trans hm)

/-- With `S = V`, the constraint of (4) is edge expansion up to size `K`. -/
theorem EdgeExpansion.locallyExpanding_univ {a₀ a : ℝ} {m K : ℕ} (h : EdgeExpansion G a₀ m)
    (ha : a ≤ a₀) (hK : K ≤ m) : LocallyExpanding G a K univ := by
  intro F _ h1 hFK
  rw [← compl_eq_univ_sdiff]
  exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (h F h1 (hFK.trans hK))

theorem EdgeExpansion.sAK_eq_one {a₀ a : ℝ} {m K : ℕ} (h : EdgeExpansion G a₀ m) (ha : a ≤ a₀)
    (hK : K ≤ m) (hn : 0 < Fintype.card V) : sAK G a K = 1 := by
  refine le_antisymm (sAK_le_one a K) ?_
  have := div_le_sAK (h.locallyExpanding_univ ha hK)
  rwa [card_univ, div_self (by exact_mod_cast hn.ne')] at this

/-- Complete graphs have edge expansion `1` for sets of at most `n/2` sites. -/
theorem edgeExpansion_top : EdgeExpansion (⊤ : SimpleGraph V) 1 (Fintype.card V / 2) := by
  intro F h1 hF
  have hc : 1 ≤ #Fᶜ := by
    rw [card_compl]; omega
  have : #F ≤ edgesBetween (⊤ : SimpleGraph V) F Fᶜ := by
    unfold edgesBetween
    have : (F ×ˢ Fᶜ).filter (fun p => (⊤ : SimpleGraph V).Adj p.1 p.2) = F ×ˢ Fᶜ := by
      refine filter_true_of_mem fun p hp => ?_
      rw [mem_product, mem_compl] at hp
      exact (SimpleGraph.top_adj _ _).2 fun h => hp.2 (h ▸ hp.1)
    rw [this, card_product]
    exact Nat.le_mul_of_pos_right _ hc
  rw [one_mul]
  exact_mod_cast this

end Expansion

section ExpanderFamily

variable {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]

/-- A family with a uniform small-set expansion constant `a₀ > 0` (for every `K` some nonempty
graph of the family has edge expansion `a₀` for sets of size at most `K`) has `θ = 1`. -/
theorem theta_eq_one_of_smallSetExpansion {a₀ : ℝ} (ha₀ : 0 < a₀)
    (h : ∀ K : ℕ, ∃ i, 0 < Fintype.card (V i) ∧ EdgeExpansion (G i) a₀ K) : theta G = 1 := by
  refine le_antisymm theta_le_one (le_theta_of_forall ha₀ fun K => ?_)
  obtain ⟨i, hn, hexp⟩ := h K
  rw [← hexp.sAK_eq_one le_rfl le_rfl hn]
  exact le_supSAK a₀ K i

/-- **Pure expander families**: edge expansion at least `a₀ > 0` for sets of size at most `n/2` in
every graph, with unbounded sizes, gives `θ = 1`. -/
theorem theta_eq_one_of_expanders {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hexp : ∀ i, EdgeExpansion (G i) a₀ (Fintype.card (V i) / 2))
    (hsize : ∀ m : ℕ, ∃ i, m ≤ Fintype.card (V i)) : theta G = 1 := by
  refine theta_eq_one_of_smallSetExpansion ha₀ fun K => ?_
  obtain ⟨i, hi⟩ := hsize (2 * K + 1)
  exact ⟨i, by omega, (hexp i).mono (by omega)⟩

/-- Non-vacuity: the complete graphs `K_{m+1}` satisfy the hypotheses of
`theta_eq_one_of_expanders` (with unbounded degree), so their `θ` is `1`. -/
theorem theta_top : theta (fun m : ℕ => (⊤ : SimpleGraph (Fin (m + 1)))) = 1 :=
  theta_eq_one_of_expanders one_pos (fun _ => edgeExpansion_top)
    (fun m => ⟨m, by rw [Fintype.card_fin]; omega⟩)

end ExpanderFamily

section Run

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
/-- **The run argument.** Let `p 0, …, p (L-1)` be distinct sites such that every neighbour in `S`
of `p i` is a path neighbour `p (i ± 1)` or, for `i = 0`, the vertex `x₀`. If `S` satisfies (4)
with `aK > 1`, then `S` contains at most `1/a` path sites. (Look at the run of `S` ending at the
last path site of `S`: if it has `K` sites its boundary is at most one edge, and otherwise it is
the whole selected part of the path, attached at `0`, with boundary at most one edge.) -/
theorem path_run_bound {L : ℕ} {p : ℕ → V} (hinj : ∀ i < L, ∀ j < L, p i = p j → i = j)
    {x₀ : V} {S : Finset V}
    (hadj : ∀ i < L, ∀ w ∈ S, G.Adj (p i) w →
      (∃ j < L, w = p j ∧ (i + 1 = j ∨ j + 1 = i)) ∨ (i = 0 ∧ w = x₀))
    {a : ℝ} {K : ℕ} (haK : 1 < a * K) (hS : LocallyExpanding G a K S) :
    a * #((range L).filter (fun i => p i ∈ S)) ≤ 1 := by
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, Nat.cast_zero, mul_zero] at haK; linarith
    · exact h
  have ha : 0 < a := by
    by_contra h
    push Not at h
    have : a * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
    linarith
  set T := (range L).filter (fun i => p i ∈ S) with hT
  have hmemT : ∀ i, i ∈ T ↔ i < L ∧ p i ∈ S := by intro i; simp [hT]
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · rw [hT0, card_empty, Nat.cast_zero, mul_zero]; exact zero_le_one
  set z := T.max' hTne with hz
  have hzT : z ∈ T := T.max'_mem hTne
  have hzmax : ∀ i ∈ T, i ≤ z := fun i hi => T.le_max' i hi
  set Q : ℕ → Prop := fun t => t ≤ z + 1 ∧ ∀ j < t, z - j ∈ T with hQ
  set t := Nat.findGreatest Q K with ht
  have hQ1 : Q 1 := ⟨by omega, fun j hj => by
    obtain rfl : j = 0 := by omega
    simpa using hzT⟩
  have hQt : Q t := Nat.findGreatest_spec hK hQ1
  have ht1 : 1 ≤ t := Nat.le_findGreatest hK hQ1
  have htK : t ≤ K := Nat.findGreatest_le K
  have htz : t ≤ z + 1 := hQt.1
  have hIT : ∀ i ∈ Icc (z + 1 - t) z, i ∈ T := by
    intro i hi
    rw [mem_Icc] at hi
    have := hQt.2 (z - i) (by omega)
    rwa [show z - (z - i) = i by omega] at this
  set F := (Icc (z + 1 - t) z).image p with hF
  have hcardF : #F = t := by
    rw [hF, card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj hij
      exact hinj i ((hmemT i).1 (hIT i hi)).1 j ((hmemT j).1 (hIT j hj)).1 hij
  have hFS : F ⊆ S := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    exact ((hmemT i).1 (hIT i hi)).2
  have hexp := hS F hFS (by omega) (by omega)
  rw [hcardF] at hexp
  -- the pairs counted by the boundary of `F` inside `G[S]`
  have hpair : ∀ q ∈ (F ×ˢ (S \ F)).filter (fun q => G.Adj q.1 q.2),
      (t ≤ z ∧ z - t ∈ T ∧ q = (p (z + 1 - t), p (z - t))) ∨ (t = z + 1 ∧ q = (p 0, x₀)) := by
    rintro ⟨u, w⟩ hq
    obtain ⟨⟨hu, hw⟩, hadj'⟩ := mem_filter.1 hq |>.imp_left mem_product.1
    have hwS : w ∈ S := (mem_sdiff.1 hw).1
    have hwF : w ∉ F := (mem_sdiff.1 hw).2
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
    have hiL := ((hmemT i).1 (hIT i hi)).1
    rw [mem_Icc] at hi
    rcases hadj i hiL w hwS hadj' with ⟨j, hjL, rfl, hij | hji⟩ | ⟨hi0, rfl⟩
    · exfalso
      by_cases hjz : j ≤ z
      · exact hwF (mem_image.2 ⟨j, mem_Icc.2 ⟨by omega, hjz⟩, rfl⟩)
      · exact hjz (hzmax j ((hmemT j).2 ⟨hjL, hwS⟩))
    · by_cases hjI : z + 1 - t ≤ j
      · exact absurd (mem_image.2 ⟨j, mem_Icc.2 ⟨hjI, by omega⟩, rfl⟩) hwF
      · left
        have hjT : j ∈ T := (hmemT j).2 ⟨hjL, hwS⟩
        refine ⟨by omega, by rwa [show z - t = j by omega], ?_⟩
        rw [show i = z + 1 - t by omega, show j = z - t by omega]
    · right
      subst hi0
      exact ⟨by omega, rfl⟩
  by_cases hc1 : t ≤ z ∧ z - t ∈ T
  · -- the run reaches `K` sites: boundary at most one edge, contradiction with `aK > 1`
    exfalso
    obtain ⟨hc1a, hc1b⟩ := hc1
    have hQs : Q (t + 1) := ⟨by omega, fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact hQt.2 j h
      · exact hc1b⟩
    have htK' : t = K := by
      by_contra hne
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self t) (by omega) hQs
    have hle : edgesBetween G F (S \ F) ≤ 1 := by
      unfold edgesBetween
      refine (card_le_card (t := {(p (z + 1 - t), p (z - t))}) ?_).trans (card_singleton _).le
      intro q hq
      rcases hpair q hq with ⟨-, -, rfl⟩ | ⟨h, -⟩
      · exact mem_singleton_self _
      · omega
    have : a * K ≤ 1 := by
      rw [← htK']
      exact hexp.trans (by exact_mod_cast hle)
    linarith
  · by_cases hc2 : t = z + 1
    · -- the run is the whole selected part of the path, attached at `0`
      have hle : edgesBetween G F (S \ F) ≤ 1 := by
        unfold edgesBetween
        refine (card_le_card (t := {(p 0, x₀)}) ?_).trans (card_singleton _).le
        intro q hq
        rcases hpair q hq with ⟨h1, h2, -⟩ | ⟨-, rfl⟩
        · exact absurd ⟨h1, h2⟩ hc1
        · exact mem_singleton_self _
      have hTt : #T ≤ t := by
        rw [hc2]
        calc #T ≤ #(range (z + 1)) := card_le_card fun i hi => mem_range.2 (by
              have := hzmax i hi; omega)
          _ = z + 1 := card_range _
      calc a * #T ≤ a * t := mul_le_mul_of_nonneg_left (by exact_mod_cast hTt) ha.le
        _ ≤ 1 := hexp.trans (by exact_mod_cast hle)
    · -- a run not attached to anything has empty boundary
      exfalso
      have h0 : edgesBetween G F (S \ F) = 0 := by
        unfold edgesBetween
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro q hq
        rcases hpair q hq with ⟨h1, h2, -⟩ | ⟨h, -⟩
        · exact hc1 ⟨h1, h2⟩
        · exact hc2 h
      rw [h0, Nat.cast_zero] at hexp
      have : (0 : ℝ) < a * t := mul_pos ha (by exact_mod_cast ht1)
      linarith

end Run

section JoinPath

variable {W : Type*}

/-- The graph of the tunable example: `E` on `W` and the path `0 – 1 – ⋯ – (L-1)` joined by one
edge between `e₀ ∈ W` and the endpoint `0` of the path. -/
def joinPath (E : SimpleGraph W) (e₀ : W) (L : ℕ) : SimpleGraph (W ⊕ Fin L) where
  Adj u v := match u, v with
    | .inl x, .inl y => E.Adj x y
    | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inl x, .inr i => x = e₀ ∧ i.val = 0
    | .inr i, .inl x => x = e₀ ∧ i.val = 0
  symm := by
    refine ⟨fun u v h => ?_⟩
    rcases u with x | i <;> rcases v with y | j
    · exact SimpleGraph.Adj.symm (G := E) h
    · exact h
    · exact h
    · exact Or.symm h
  loopless := by
    refine ⟨fun u h => ?_⟩
    rcases u with x | i
    · exact E.loopless.irrefl x h
    · rcases h with h | h <;> omega

variable (E : SimpleGraph W) (e₀ : W) (L : ℕ)

instance [DecidableEq W] [DecidableRel E.Adj] : DecidableRel (joinPath E e₀ L).Adj :=
  fun u v => match u, v with
    | .inl x, .inl y => inferInstanceAs (Decidable (E.Adj x y))
    | .inr i, .inr j => inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))
    | .inl x, .inr i => inferInstanceAs (Decidable (x = e₀ ∧ i.val = 0))
    | .inr i, .inl x => inferInstanceAs (Decidable (x = e₀ ∧ i.val = 0))

variable {E e₀ L}

@[simp] theorem joinPath_adj_inl_inl {x y : W} :
    (joinPath E e₀ L).Adj (.inl x) (.inl y) ↔ E.Adj x y := Iff.rfl

@[simp] theorem joinPath_adj_inr_inr {i j : Fin L} :
    (joinPath E e₀ L).Adj (.inr i) (.inr j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

@[simp] theorem joinPath_adj_inr_inl {i : Fin L} {x : W} :
    (joinPath E e₀ L).Adj (.inr i) (.inl x) ↔ x = e₀ ∧ i.val = 0 := Iff.rfl

/-- The path sites of `joinPath`, indexed by `ℕ` (junk value `inl e₀` beyond the path). -/
def pathSite (e₀ : W) (L : ℕ) (i : ℕ) : W ⊕ Fin L :=
  if h : i < L then .inr ⟨i, h⟩ else .inl e₀

theorem pathSite_of_lt {i : ℕ} (h : i < L) : pathSite e₀ L i = .inr ⟨i, h⟩ := by
  simp [pathSite, h]

variable [Fintype W] [DecidableEq W] [DecidableRel E.Adj]

/-- In `joinPath`, a set satisfying (4) with `aK > 1` has at most `|W| + 1/a` sites. -/
theorem joinPath_card_le {a : ℝ} {K : ℕ} (haK : 1 < a * K) {S : Finset (W ⊕ Fin L)}
    (hS : LocallyExpanding (joinPath E e₀ L) a K S) :
    a * #S ≤ a * Fintype.card W + 1 := by
  have ha : 0 < a := by
    by_contra h
    push Not at h
    have : a * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
    linarith
  have hrun := path_run_bound (G := joinPath E e₀ L) (p := pathSite e₀ L) (L := L)
    (fun i hi j hj hij => by
      rw [pathSite_of_lt hi, pathSite_of_lt hj, Sum.inr.injEq, Fin.mk.injEq] at hij
      exact hij)
    (x₀ := .inl e₀)
    (fun i hi w _ hadj' => by
      rw [pathSite_of_lt hi] at hadj'
      rcases w with x | j
      · rw [joinPath_adj_inr_inl] at hadj'
        exact Or.inr ⟨hadj'.2, by rw [hadj'.1]⟩
      · rw [joinPath_adj_inr_inr] at hadj'
        exact Or.inl ⟨j.val, j.isLt, by rw [pathSite_of_lt j.isLt], hadj'⟩)
    haK hS
  have hsplit := card_filter_add_card_filter_not (s := S) (fun v => v.isLeft)
  have hleft : #(S.filter (fun v => v.isLeft)) ≤ Fintype.card W := by
    rw [← card_univ (α := W), ← card_map (Function.Embedding.inl (α := W) (β := Fin L))]
    refine card_le_card fun v hv => ?_
    rw [mem_filter] at hv
    rcases v with x | i
    · exact mem_map_of_mem _ (mem_univ x)
    · simp at hv
  have hright : #(S.filter (fun v => ¬ v.isLeft)) ≤
      #((range L).filter (fun i => pathSite e₀ L i ∈ S)) := by
    refine (card_le_card (t := ((range L).filter (fun i => pathSite e₀ L i ∈ S)).image
      (pathSite e₀ L)) fun v hv => ?_).trans card_image_le
    rw [mem_filter] at hv
    rcases v with x | i
    · simp at hv
    · refine mem_image.2 ⟨i.val, mem_filter.2 ⟨mem_range.2 i.isLt, ?_⟩, ?_⟩
      · rw [pathSite_of_lt i.isLt]; exact hv.1
      · rw [pathSite_of_lt i.isLt]
  have hS' : (#S : ℝ) ≤ Fintype.card W + #((range L).filter (fun i => pathSite e₀ L i ∈ S)) := by
    rw [← hsplit]; push_cast
    exact add_le_add (by exact_mod_cast hleft) (by exact_mod_cast hright)
  nlinarith

/-- For `a ≤ a₀` and `K ≤ |W|/2`, the expander part witnesses `s_{a,K} ≥ |W|/(|W| + L)`. -/
theorem le_sAK_joinPath {a₀ a : ℝ} {K : ℕ} (hexp : EdgeExpansion E a₀ (Fintype.card W / 2))
    (ha : a ≤ a₀) (hK : K ≤ Fintype.card W / 2) :
    (Fintype.card W : ℝ) / (Fintype.card W + L) ≤ sAK (joinPath E e₀ L) a K := by
  set S₀ := (univ : Finset W).map (Function.Embedding.inl (α := W) (β := Fin L)) with hS₀
  have hloc : LocallyExpanding (joinPath E e₀ L) a K S₀ := by
    intro F hF h1 hFK
    set F' := (univ : Finset W).filter (fun x => Sum.inl x ∈ F) with hF'
    have hFF' : F'.map (Function.Embedding.inl (α := W) (β := Fin L)) = F := by
      ext v
      constructor
      · intro hv
        obtain ⟨x, hx, rfl⟩ := mem_map.1 hv
        exact (mem_filter.1 hx).2
      · intro hv
        obtain ⟨x, -, rfl⟩ := mem_map.1 (hF hv)
        exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ x, hv⟩)
    have hcard : #F' = #F := by rw [← hFF', card_map]
    have h' := hexp F' (hcard ▸ h1) (hcard ▸ hFK.trans hK)
    rw [hcard] at h'
    refine (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (h'.trans ?_)
    have : edgesBetween E F' F'ᶜ ≤ edgesBetween (joinPath E e₀ L) F (S₀ \ F) := by
      unfold edgesBetween
      refine card_le_card_of_injOn (fun q => (Sum.inl q.1, Sum.inl q.2)) ?_ ?_
      · rintro ⟨x, y⟩ hq
        obtain ⟨⟨hx, hy⟩, hxy⟩ := (mem_filter.1 (mem_coe.1 hq)).imp_left mem_product.1
        have hx' : Sum.inl x ∈ F := (mem_filter.1 hx).2
        have hy' : Sum.inl y ∉ F := fun h => (mem_compl.1 hy) (mem_filter.2 ⟨mem_univ y, h⟩)
        refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hx', mem_sdiff.2 ⟨?_, hy'⟩⟩, hxy⟩)
        exact mem_map_of_mem _ (mem_univ y)
      · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        rw [h.1, h.2]
    exact_mod_cast this
  have := div_le_sAK hloc
  rwa [hS₀, card_map, card_univ, Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at this

/-- In `joinPath`, for `aK > 1`: `s_{a,K} ≤ (|W| + 1/a)/(|W| + L)`. -/
theorem sAK_joinPath_le {a : ℝ} {K : ℕ} (haK : 1 < a * K) :
    sAK (joinPath E e₀ L) a K ≤ (Fintype.card W + 1 / a) / (Fintype.card W + L) := by
  have ha : 0 < a := by
    by_contra h
    push Not at h
    have : a * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
    linarith
  obtain ⟨S, hS, heq⟩ := exists_sAK (G := joinPath E e₀ L) a K
  rw [heq, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  gcongr
  have h1 := joinPath_card_le haK hS
  rw [show (Fintype.card W : ℝ) + 1 / a = (a * Fintype.card W + 1) / a by field_simp,
    le_div_iff₀ ha]
  linarith

end JoinPath

section Tunable

variable {W : ℕ → Type*} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  (E : ∀ j, SimpleGraph (W j)) [∀ j, DecidableRel (E j).Adj] (e₀ : ∀ j, W j) (L : ℕ → ℕ)

/-- **The tunable example.** Let `G_j` join a graph `E_j` on `N_j` sites and a path on `L_j`
sites by one edge at an endpoint of the path. If the `E_j` have edge expansion at least `a₀ > 0`
for sets of size at most `N_j/2`, `N_j → ∞` and `N_j/(N_j + L_j) → u`, then `θ = u`. -/
theorem theta_joinPath {a₀ u : ℝ} (ha₀ : 0 < a₀)
    (hexp : ∀ j, EdgeExpansion (E j) a₀ (Fintype.card (W j) / 2))
    (hN : Tendsto (fun j => Fintype.card (W j)) atTop atTop)
    (hu : Tendsto (fun j => (Fintype.card (W j) : ℝ) / (Fintype.card (W j) + L j)) atTop (𝓝 u)) :
    theta (fun j => joinPath (E j) (e₀ j) (L j)) = u := by
  set N : ℕ → ℝ := fun j => Fintype.card (W j) with hNdef
  have hu0 : 0 ≤ u := ge_of_tendsto' hu fun j => by positivity
  have hcard : ∀ j, Fintype.card (W j ⊕ Fin (L j)) = Fintype.card (W j) + L j := fun j => by
    rw [Fintype.card_sum, Fintype.card_fin]
  apply le_antisymm
  · -- upper bound: for `a > 0` and `K` large, `s_{a,K}(G_j) ≤ u + η` for every `j`
    refine theta_le fun a ha => le_of_forall_pos_le_add fun η hη => ?_
    have hn : Tendsto (fun j => (Fintype.card (W j) : ℝ) + L j) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right (Nat.cast_nonneg _))
        (tendsto_natCast_atTop_atTop.comp hN)
    have hlim : Tendsto (fun j => (Fintype.card (W j) + 1 / a) / (Fintype.card (W j) + L j))
        atTop (𝓝 (u + 0)) := by
      have h2 : Tendsto (fun j => (1 / a) * ((Fintype.card (W j) : ℝ) + L j)⁻¹) atTop
          (𝓝 ((1 / a) * 0)) := (tendsto_inv_atTop_zero.comp hn).const_mul _
      rw [mul_zero] at h2
      refine (hu.add h2).congr fun j => ?_
      rw [add_div, div_eq_mul_inv (1 / a)]
    rw [add_zero] at hlim
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hlim.eventually_le_const (lt_add_of_pos_right u hη))
    set K : ℕ := max ((range j₀).sup fun j => Fintype.card (W j) + L j) (⌈1 / a⌉₊ + 1) with hK
    have haK : 1 < a * K := by
      have h1 : (1 / a) < K := by
        calc 1 / a ≤ ⌈1 / a⌉₊ := Nat.le_ceil _
          _ < (⌈1 / a⌉₊ + 1 : ℕ) := by push_cast; linarith
          _ ≤ K := by exact_mod_cast le_max_right _ _
      rwa [div_lt_iff₀ ha, mul_comm] at h1
    refine (thetaInner_le_supSAK a K).trans (supSAK_le (by positivity) fun j => ?_)
    by_cases hj : j < j₀
    · rw [sAK_eq_zero ha]
      · positivity
      · rw [hcard]
        exact (le_sup (f := fun j => Fintype.card (W j) + L j) (mem_range.2 hj)).trans
          (le_max_left _ _)
    · exact (sAK_joinPath_le haK).trans (hj₀ j (not_lt.1 hj))
  · -- lower bound: with `a = a₀`, the expanders eventually witness `s ≥ N_j/(N_j + L_j)`
    refine le_theta_of_forall ha₀ fun K => le_of_tendsto hu ?_
    filter_upwards [tendsto_atTop.1 hN (2 * K)] with j hj
    have hK : K ≤ Fintype.card (W j) / 2 := by
      have : 2 * K ≤ Fintype.card (W j) := hj
      omega
    have h1 := le_sAK_joinPath (E := E j) (e₀ := e₀ j) (L := L j) (a := a₀) (hexp j) le_rfl hK
    have h2 := le_supSAK (G := fun j => joinPath (E j) (e₀ j) (L j)) a₀ K j
    exact h1.trans h2

/-- Non-vacuity of `theta_joinPath`: complete graphs `K_{j+1}` joined to paths on `j + 1` sites
(`u = 1/2`; the complete graphs have unbounded degree). -/
theorem theta_joinPath_top :
    theta (fun j : ℕ => joinPath (⊤ : SimpleGraph (Fin (j + 1))) 0 (j + 1)) = 1 / 2 := by
  refine theta_joinPath (W := fun j => Fin (j + 1)) (fun j => (⊤ : SimpleGraph (Fin (j + 1))))
    (fun j => (0 : Fin (j + 1))) (fun j => j + 1) (a₀ := 1) one_pos
    (fun _ => edgeExpansion_top) ?_ ?_
  · simp only [Fintype.card_fin]
    exact tendsto_add_atTop_nat 1
  · refine tendsto_const_nhds.congr fun j => ?_
    simp only [Fintype.card_fin]
    push_cast
    field_simp
    ring

end Tunable

section Paths

/-- In a path, a set satisfying (4) with `aK > 1` is empty. -/
theorem locallyExpanding_pathGraph_eq_empty {m K : ℕ} {a : ℝ} (haK : 1 < a * K)
    {S : Finset (Fin m)} (hS : LocallyExpanding (SimpleGraph.pathGraph m) a K S) : S = ∅ := by
  have ha : 0 < a := by
    by_contra h
    push Not at h
    have : a * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
    linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact eq_empty_of_isEmpty S
  set p : ℕ → Fin m := fun i => ⟨i % m, Nat.mod_lt _ hm⟩ with hp
  have hp_lt : ∀ i (h : i < m), p i = ⟨i, h⟩ := fun i h => by
    simp only [hp, Fin.mk.injEq]; exact Nat.mod_eq_of_lt h
  have hrun := path_run_bound (G := SimpleGraph.pathGraph m) (p := p) (L := m)
    (fun i hi j hj hij => by
      rw [hp_lt i hi, hp_lt j hj, Fin.mk.injEq] at hij
      exact hij)
    (x₀ := ⟨0, hm⟩)
    (fun i hi w _ hadj' => by
      rw [hp_lt i hi, SimpleGraph.pathGraph_adj] at hadj'
      exact Or.inl ⟨w.val, w.isLt, by rw [hp_lt w.val w.isLt], hadj'⟩)
    haK hS
  have hcard : #S ≤ #((range m).filter (fun i => p i ∈ S)) := by
    refine (card_le_card (t := ((range m).filter (fun i => p i ∈ S)).image p)
      fun v hv => ?_).trans card_image_le
    exact mem_image.2 ⟨v.val, mem_filter.2 ⟨mem_range.2 v.isLt, by rw [hp_lt _ v.isLt]; exact hv⟩,
      by rw [hp_lt _ v.isLt]⟩
  refine hS.eq_empty ha ?_
  have h1 : a * #S ≤ 1 := (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) ha.le).trans hrun
  have : (#S : ℝ) < K := by
    by_contra h
    push Not at h
    have : a * K ≤ a * #S := mul_le_mul_of_nonneg_left h ha.le
    linarith
  exact_mod_cast this.le

theorem sAK_pathGraph {m K : ℕ} {a : ℝ} (haK : 1 < a * K) :
    sAK (SimpleGraph.pathGraph m) a K = 0 := by
  obtain ⟨S, hS, heq⟩ := exists_sAK (G := SimpleGraph.pathGraph m) a K
  rw [heq, locallyExpanding_pathGraph_eq_empty haK hS, card_empty, Nat.cast_zero, zero_div]

/-- **Pure paths**: the family of all paths has `θ = 0`. -/
theorem theta_pathGraph : theta (fun m : ℕ => SimpleGraph.pathGraph m) = 0 := by
  refine le_antisymm (theta_le_of_forall fun a ha => ⟨⌈1 / a⌉₊ + 1, ?_⟩) theta_nonneg
  have haK : 1 < a * (⌈1 / a⌉₊ + 1 : ℕ) := by
    have h1 : 1 / a < (⌈1 / a⌉₊ + 1 : ℕ) := by
      calc 1 / a ≤ ⌈1 / a⌉₊ := Nat.le_ceil _
        _ < (⌈1 / a⌉₊ + 1 : ℕ) := by push_cast; linarith
    rwa [div_lt_iff₀ ha, mul_comm] at h1
  exact supSAK_le le_rfl fun m => (sAK_pathGraph haK).le

theorem pathGraph_degree_le (m : ℕ) (v : Fin m) : (SimpleGraph.pathGraph m).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card_of_injOn (t := ({v.val + 1, v.val - 1} : Finset ℕ)) (fun w => w.val)
    ?_ Fin.val_injective.injOn).trans card_le_two
  intro w hw
  rw [mem_coe, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
  rw [mem_coe, mem_insert, mem_singleton]
  simp only
  omega

/-- Non-vacuity of `hyperfinite_of_theta_eq_zero`: paths (degree at most `2`, `θ = 0`) form a
hyperfinite family. -/
theorem hyperfinite_pathGraph : Hyperfinite (fun m : ℕ => SimpleGraph.pathGraph m) :=
  hyperfinite_of_theta_eq_zero (D := 2) (fun m v => pathGraph_degree_le m v) theta_pathGraph

end Paths

section Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
/-- The constraint of (4) only involves adjacency inside `S`. -/
theorem LocallyExpanding.congr {G' : SimpleGraph V} [DecidableRel G'.Adj] {a : ℝ} {K : ℕ}
    {S : Finset V} (h : LocallyExpanding G a K S)
    (hadj : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w ↔ G'.Adj u w) : LocallyExpanding G' a K S := by
  intro F hF h1 hFK
  have := h F hF h1 hFK
  have heq : edgesBetween G F (S \ F) = edgesBetween G' F (S \ F) := by
    unfold edgesBetween
    congr 1
    refine filter_congr fun q hq => ?_
    rw [mem_product] at hq
    exact hadj q.1 (hF hq.1) q.2 (mem_sdiff.1 hq.2).1
  rwa [heq] at this

omit [Fintype V] [DecidableEq V] in
/-- `edgesBetween` is invariant under graph isomorphisms. -/
theorem edgesBetween_map {V' : Type*} [DecidableEq V'] {G' : SimpleGraph V'}
    [DecidableRel G'.Adj] (φ : V ≃ V') (hφ : ∀ u w, G'.Adj (φ u) (φ w) ↔ G.Adj u w)
    (F T : Finset V) :
    edgesBetween G' (F.map φ.toEmbedding) (T.map φ.toEmbedding) = edgesBetween G F T := by
  unfold edgesBetween
  refine card_nbij' (fun q => (φ.symm q.1, φ.symm q.2)) (fun q => (φ q.1, φ q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨u, w⟩ hq
    simp only [mem_coe, mem_filter, mem_product, mem_map_equiv] at hq ⊢
    refine ⟨hq.1, ?_⟩
    rw [← hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hq.2
  · rintro ⟨u, w⟩ hq
    simp only [mem_coe, mem_filter, mem_product, mem_map_equiv, Equiv.symm_apply_apply] at hq ⊢
    exact ⟨hq.1, (hφ u w).2 hq.2⟩
  · rintro ⟨u, w⟩ _
    simp
  · rintro ⟨u, w⟩ _
    simp

omit [Fintype V] in
/-- The constraint of (4) is invariant under graph isomorphisms. -/
theorem LocallyExpanding.map {V' : Type*} [Fintype V'] [DecidableEq V'] {G' : SimpleGraph V'}
    [DecidableRel G'.Adj] (φ : V ≃ V') (hφ : ∀ u w, G'.Adj (φ u) (φ w) ↔ G.Adj u w) {a : ℝ}
    {K : ℕ} {S : Finset V} (h : LocallyExpanding G a K S) :
    LocallyExpanding G' a K (S.map φ.toEmbedding) := by
  intro F' hF' h1 hFK
  set F := F'.map φ.symm.toEmbedding with hF
  have hFF : F.map φ.toEmbedding = F' := by
    rw [hF, Finset.map_map]
    convert map_refl (s := F')
    ext v; simp
  have hFS : F ⊆ S := by
    intro v hv
    have : φ v ∈ S.map φ.toEmbedding := hF' (by rw [← hFF]; exact mem_map_of_mem _ hv)
    simpa using this
  have hcard : #F = #F' := by rw [hF, card_map]
  have := h F hFS (hcard ▸ h1) (hcard ▸ hFK)
  rw [← hFF, ← map_sdiff, edgesBetween_map φ hφ, card_map]
  exact this

end Transport

section Cycles

theorem Fin.val_sub_cases {n : ℕ} (a b : Fin n) :
    ((a - b).val = a.val - b.val ∧ b.val ≤ a.val) ∨
      ((a - b).val = n + a.val - b.val ∧ a.val < b.val) := by
  rcases le_or_gt b a with h | h
  · exact Or.inl ⟨Fin.sub_val_of_le h, h⟩
  · exact Or.inr ⟨Fin.coe_sub_iff_lt.2 h, h⟩

/-- Adjacency in the cycle `0 – 1 – ⋯ – (m-1) – 0`, in terms of values. -/
theorem cycleGraph_adj_val {m : ℕ} {u w : Fin m} (h : (SimpleGraph.cycleGraph m).Adj u w) :
    u.val + 1 = w.val ∨ w.val + 1 = u.val ∨ (u.val = 0 ∧ w.val + 1 = m) ∨
      (w.val = 0 ∧ u.val + 1 = m) := by
  rw [SimpleGraph.cycleGraph_adj'] at h
  have hu := u.isLt
  have hw := w.isLt
  rcases Fin.val_sub_cases u w with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases Fin.val_sub_cases w u with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega

theorem cycleGraph_adj_of_succ {m : ℕ} {u w : Fin m} (h : u.val + 1 = w.val) :
    (SimpleGraph.cycleGraph m).Adj u w := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [Fin.sub_val_of_le (Fin.le_def.2 (by omega))]
  omega

/-- In a cycle, a set satisfying (4) with `aK > 2` is empty. -/
theorem locallyExpanding_cycleGraph_eq_empty {m K : ℕ} {a : ℝ} (haK : 2 < a * K)
    {S : Finset (Fin m)} (hS : LocallyExpanding (SimpleGraph.cycleGraph m) a K S) : S = ∅ := by
  have ha : 0 < a := by
    by_contra h
    push Not at h
    have : a * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
    linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact eq_empty_of_isEmpty S
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  by_cases hSu : S = univ
  · -- the whole cycle: an arc of `K` sites has at most two boundary edges
    by_contra hne
    have hKm : K < m' + 1 := by
      have := hS.lt_card ha (nonempty_iff_ne_empty.2 hne)
      rw [hSu, card_univ, Fintype.card_fin] at this
      exact this
    have hK1 : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h, Nat.cast_zero, mul_zero] at haK; linarith
      · exact h
    set F := Iio (⟨K, hKm⟩ : Fin (m' + 1)) with hF
    have hcardF : #F = K := by rw [hF, Fin.card_Iio]
    have hmemF : ∀ v : Fin (m' + 1), v ∈ F ↔ v.val < K := fun v => by
      rw [hF, mem_Iio, Fin.lt_def]
    have h := hS F (subset_univ _ |>.trans hSu.ge) (by omega) (by omega)
    rw [hcardF] at h
    have hle : edgesBetween (SimpleGraph.cycleGraph (m' + 1)) F (S \ F) ≤ 2 := by
      unfold edgesBetween
      refine (card_le_card (t := {((⟨K - 1, by omega⟩ : Fin (m' + 1)), ⟨K, hKm⟩),
        ((⟨0, by omega⟩ : Fin (m' + 1)), ⟨m', by omega⟩)}) ?_).trans card_le_two
      rintro ⟨u, w⟩ hq
      obtain ⟨⟨hu, hw⟩, hadj'⟩ := mem_filter.1 hq |>.imp_left mem_product.1
      have hu' := (hmemF u).1 hu
      have hw' : ¬ w.val < K := fun h => (mem_sdiff.1 hw).2 ((hmemF w).2 h)
      have hwl := w.isLt
      rw [mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff,
        Fin.ext_iff, Fin.ext_iff]
      rcases cycleGraph_adj_val hadj' with h | h | h | h <;> simp only at h ⊢ <;> omega
    have : a * K ≤ 2 := h.trans (by exact_mod_cast hle)
    linarith
  · -- some site `c` is not selected: rotate it to `m'` and compare with the path
    obtain ⟨c, hc⟩ : ∃ c, c ∉ S := by
      by_contra h
      push Not at h
      exact hSu (eq_univ_of_forall h)
    set r : Fin (m' + 1) := Fin.last m' - c with hr
    set φ : Fin (m' + 1) ≃ Fin (m' + 1) := Equiv.addRight r with hφ
    have hrot : ∀ u w, (SimpleGraph.cycleGraph (m' + 1)).Adj (φ u) (φ w) ↔
        (SimpleGraph.cycleGraph (m' + 1)).Adj u w := fun u w => by
      rw [SimpleGraph.cycleGraph_adj', SimpleGraph.cycleGraph_adj']
      simp only [hφ, Equiv.coe_addRight, add_sub_add_right_eq_sub]
    have hS' := hS.map φ hrot
    have hlast : Fin.last m' ∉ S.map φ.toEmbedding := by
      intro h
      obtain ⟨v, hv, hveq⟩ := mem_map.1 h
      have : v = c := by
        simp only [hφ, Equiv.coe_toEmbedding, Equiv.coe_addRight, hr] at hveq
        rw [eq_sub_of_add_eq hveq, sub_sub_cancel]
      exact hc (this ▸ hv)
    have hpath := hS'.congr (G' := SimpleGraph.pathGraph (m' + 1)) fun u hu w hw => by
      have hu' : u.val < m' := by
        have : u ≠ Fin.last m' := fun h => hlast (h ▸ hu)
        have := Fin.val_lt_last this
        simpa using this
      have hw' : w.val < m' := by
        have : w ≠ Fin.last m' := fun h => hlast (h ▸ hw)
        have := Fin.val_lt_last this
        simpa using this
      rw [SimpleGraph.pathGraph_adj]
      constructor
      · intro h
        rcases cycleGraph_adj_val h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · omega
        · omega
      · rintro (h | h)
        · exact cycleGraph_adj_of_succ h
        · exact (cycleGraph_adj_of_succ h).symm
    have h1 : 1 < a * K := by linarith
    have := locallyExpanding_pathGraph_eq_empty h1 hpath
    rwa [map_eq_empty] at this

theorem sAK_cycleGraph {m K : ℕ} {a : ℝ} (haK : 2 < a * K) :
    sAK (SimpleGraph.cycleGraph m) a K = 0 := by
  obtain ⟨S, hS, heq⟩ := exists_sAK (G := SimpleGraph.cycleGraph m) a K
  rw [heq, locallyExpanding_cycleGraph_eq_empty haK hS, card_empty, Nat.cast_zero, zero_div]

/-- **Cycles**: the family of all cycles has `θ = 0`. -/
theorem theta_cycleGraph : theta (fun m : ℕ => SimpleGraph.cycleGraph m) = 0 := by
  refine le_antisymm (theta_le_of_forall fun a ha => ⟨⌈2 / a⌉₊ + 1, ?_⟩) theta_nonneg
  have haK : 2 < a * (⌈2 / a⌉₊ + 1 : ℕ) := by
    have h1 : 2 / a < (⌈2 / a⌉₊ + 1 : ℕ) := by
      calc 2 / a ≤ ⌈2 / a⌉₊ := Nat.le_ceil _
        _ < (⌈2 / a⌉₊ + 1 : ℕ) := by push_cast; linarith
    rwa [div_lt_iff₀ ha, mul_comm] at h1
  exact supSAK_le le_rfl fun m => (sAK_cycleGraph haK).le

end Cycles

end Cap
end Irrev
