import IrrevPeelBall
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The cut hypothesis `a_K(G) ≥ a` and the peeling argument, eq. (12)

Section "Finding a region that expands" of `arrow.tex` (PR 126), paragraph "A large induced
subgraph".

* `crossingEdges G f`: edges of `G` whose endpoints get different labels under `f`; a labelling
  `f` describes the partition of the sites into its level sets.
* `Admissible K f`: every part has at most `K` sites.
* `CutHypothesis G K a`: every partition into parts of size at most `K` has at least `a·n`
  crossing edges, i.e. `a_K(G) ≥ a` (`le_cutDensity_iff`, with `cutDensity G K = a_K(G)`);
  `CutHypothesis.apply` gives it for labellings by any type.
* `Expansion12 G H K γ`: eq. (12), `|B_1(S)| ≥ (1+γ)|S|` for every `S ⊆ H` with `|S| ≤ K`, balls
  in the induced subgraph on `H`.
* `exists_expanding_region`: under `a_K(G) ≥ a`, `a > 0`, `K ≥ 1` and maximum degree `≤ D` there is
  `H` with `a n ≤ D |H|`, eq. (12) with `γ = a/(2D)`, and every component of `G[H]` of size `> K`.

The proof follows the paper: peel off sets `S` with `|S| ≤ K` and fewer than `a|S|/2` edges to the
rest while possible (here: strong induction on `|H|`, keeping a labelling of the peeled sites by a
representative of their peeled set). Counting is done with ordered adjacent pairs, which number
twice the edges.
-/

namespace Irrev
namespace Peel

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section Cut

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edges of `G` crossing the partition into the level sets of `f`. -/
def crossingEdges {ι : Type*} [DecidableEq ι] (f : V → ι) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ¬ (e.map f).IsDiag)

/-- The partition into level sets of `f` has parts of size at most `K`. -/
def Admissible {ι : Type*} [DecidableEq ι] (K : ℕ) (f : V → ι) : Prop :=
  ∀ i, #(univ.filter (fun v => f v = i)) ≤ K

/-- The finite cut hypothesis `a_K(G) ≥ a` of Theorem 2: every partition of the `n` sites into
parts of size at most `K` has at least `a·n` crossing edges. Partitions are encoded by a labelling
`V → V` (a representative per part); `CutHypothesis.apply` gives the same bound for labellings by
an arbitrary type. -/
def CutHypothesis (K : ℕ) (a : ℝ) : Prop :=
  ∀ f : V → V, Admissible K f → a * Fintype.card V ≤ #(crossingEdges G f)

/-- `a_K(G)`: the minimum over partitions into parts of size at most `K` of the number of
crossing edges per site. -/
noncomputable def cutDensity (K : ℕ) : ℝ :=
  ⨅ f : {f : V → V // Admissible K f}, (#(crossingEdges G f.1) : ℝ) / Fintype.card V

variable {G}

omit [DecidableEq V] in
theorem crossingEdges_mk {ι : Type*} [DecidableEq ι] (f : V → ι) (u w : V) :
    s(u, w) ∈ crossingEdges G f ↔ G.Adj u w ∧ f u ≠ f w := by
  simp [crossingEdges, Sym2.map_mk]

/-- A representative of the level set of `g` through `v`. -/
noncomputable def rep {ι : Type*} (g : V → ι) (v : V) : V :=
  @Classical.epsilon V ⟨v⟩ (fun u => g u = g v)

omit [Fintype V] [DecidableEq V] in
theorem rep_spec {ι : Type*} (g : V → ι) (v : V) : g (rep g v) = g v :=
  @Classical.epsilon_spec V (fun u => g u = g v) ⟨v, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem rep_eq_rep_iff {ι : Type*} (g : V → ι) (u v : V) : rep g u = rep g v ↔ g u = g v := by
  constructor
  · intro h
    have h1 := rep_spec g u
    rw [h, rep_spec g v] at h1
    exact h1.symm
  · intro h
    unfold rep
    have : (fun w => g w = g u) = (fun w => g w = g v) := by rw [h]
    rw [this]

/-- The cut hypothesis applies to partitions given by labellings with values in any type. -/
theorem CutHypothesis.apply {K : ℕ} {a : ℝ} (hcut : CutHypothesis G K a) {ι : Type*}
    [DecidableEq ι] (g : V → ι) (hg : Admissible K g) :
    a * Fintype.card V ≤ #(crossingEdges G g) := by
  have hadm : Admissible K (rep g) := by
    intro i
    by_cases hi : ∃ v, rep g v = i
    · obtain ⟨v, rfl⟩ := hi
      have : univ.filter (fun w => rep g w = rep g v) = univ.filter (fun w => g w = g v) := by
        ext w; simp [rep_eq_rep_iff]
      rw [this]; exact hg _
    · push Not at hi
      have : univ.filter (fun w => rep g w = i) = ∅ := by
        ext w; simp [hi w]
      rw [this, card_empty]; exact Nat.zero_le _
  have hcr : crossingEdges G (rep g) = crossingEdges G g := by
    ext e
    induction e using Sym2.ind with
    | _ u w => rw [crossingEdges_mk, crossingEdges_mk, Ne, Ne, rep_eq_rep_iff]
  rw [← hcr]
  exact hcut _ hadm

/-- `CutHypothesis G K a` is `a_K(G) ≥ a` (for a nonempty graph and `K ≥ 1`, so that admissible
partitions exist). -/
theorem le_cutDensity_iff (hn : 0 < Fintype.card V) {K : ℕ} (hK : 1 ≤ K) (a : ℝ) :
    a ≤ cutDensity G K ↔ CutHypothesis G K a := by
  have hne : Nonempty {f : V → V // Admissible K f} := by
    refine ⟨⟨id, fun i => ?_⟩⟩
    have : univ.filter (fun v : V => id v = i) = {i} := by ext v; simp
    rw [this, card_singleton]; exact hK
  have hbdd : BddBelow (Set.range fun f : {f : V → V // Admissible K f} =>
      (#(crossingEdges G f.1) : ℝ) / Fintype.card V) := (Set.finite_range _).bddBelow
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  rw [cutDensity, le_ciInf_iff hbdd]
  constructor
  · intro h f hf
    have := h ⟨f, hf⟩
    rwa [le_div_iff₀ hn'] at this
  · intro h f
    rw [le_div_iff₀ hn']
    exact h f.1 f.2

end Cut

section Counting

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered adjacent pairs `(u, w)` with `u ∈ S` and `w ∈ T`: for disjoint `S`, `T` this is the
number of edges between `S` and `T`. -/
def edgesBetween (S T : Finset V) : ℕ :=
  #((S ×ˢ T).filter (fun p => G.Adj p.1 p.2))

variable {G}

omit [Fintype V] [DecidableEq V] in
theorem edgesBetween_comm (S T : Finset V) : edgesBetween G S T = edgesBetween G T S := by
  unfold edgesBetween
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p hp
    rw [mem_coe, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _; rfl
  · intro p _; rfl

omit [DecidableEq V] in
theorem edgesBetween_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (S T : Finset V) :
    edgesBetween G S T ≤ D * #S := by
  unfold edgesBetween
  rw [card_filter, sum_product]
  calc ∑ u ∈ S, ∑ w ∈ T, (if G.Adj (u, w).1 (u, w).2 then 1 else 0)
      ≤ ∑ _u ∈ S, D := by
        apply sum_le_sum
        intro u _
        rw [← card_filter]
        calc #(T.filter (fun w => G.Adj (u, w).1 (u, w).2)) ≤ #(G.neighborFinset u) :=
              card_le_card (fun w hw => by
                rw [mem_filter] at hw
                exact (G.mem_neighborFinset u w).2 hw.2)
          _ ≤ D := hD u
    _ = D * #S := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Twice the number of crossing edges is the number of crossing ordered adjacent pairs. -/
theorem two_mul_card_crossingEdges (f : V → V) :
    2 * #(crossingEdges G f) =
      #((univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2)) := by
  let G' : SimpleGraph V :=
    { Adj := fun u w => G.Adj u w ∧ f u ≠ f w
      symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  let _ : DecidableRel G'.Adj := fun u w => inferInstanceAs (Decidable (G.Adj u w ∧ f u ≠ f w))
  have hE : G'.edgeFinset = crossingEdges G f := by
    ext e
    induction e using Sym2.ind with
    | _ u w => rw [crossingEdges_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rw [← hE, ← SimpleGraph.sum_degrees_eq_twice_card_edges, card_filter, sum_product]
  refine sum_congr rfl (fun u _ => ?_)
  rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

end Counting

section Peeling

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Eq. (12)** of `arrow.tex`: every `S ⊆ H` with `|S| ≤ K` satisfies `|B_1(S)| ≥ (1+γ)|S|`, the
ball being taken in the induced subgraph on `H`. -/
def Expansion12 (H : Finset V) (K : ℕ) (γ : ℝ) : Prop :=
  ∀ S ⊆ H, #S ≤ K → (1 + γ) * #S ≤ #(ball (restrict G H) 1 S)

/-- Ordered adjacent pairs crossing the labelling `f` and not lying inside `H`. -/
def peelWeight (f : V → V) (H : Finset V) : ℕ :=
  #((univ ×ˢ univ : Finset (V × V)).filter
    (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2 ∧ ¬ (p.1 ∈ H ∧ p.2 ∈ H)))

/-- Invariant of the peeling: the removed sites `Hᶜ` carry a labelling into parts of size at most
`K`, the remaining sites are singletons, and the removed parts have together fewer than
`a |Hᶜ| / 2` edges to later parts (counted as ordered pairs: at most `a |Hᶜ|`). -/
def PeelInvariant (K : ℕ) (a : ℝ) (H : Finset V) : Prop :=
  ∃ f : V → V, Admissible K f ∧ (∀ v ∈ H, f v = v) ∧ (∀ v ∉ H, f v ∉ H) ∧
    (peelWeight G f H : ℝ) ≤ a * #Hᶜ

/-- No further peeling step is possible: every nonempty `S ⊆ H` with `|S| ≤ K` has at least
`a|S|/2` edges to `H \ S`. -/
def PeelStable (K : ℕ) (a : ℝ) (H : Finset V) : Prop :=
  ∀ S ⊆ H, S.Nonempty → #S ≤ K → a * #S ≤ 2 * (edgesBetween G S (H \ S) : ℝ)

variable {G}

theorem peelInvariant_univ {K : ℕ} (hK : 1 ≤ K) (a : ℝ) : PeelInvariant G K a univ := by
  refine ⟨id, fun i => ?_, fun v _ => rfl, fun v hv => absurd (mem_univ v) hv, ?_⟩
  · have : univ.filter (fun v : V => id v = i) = {i} := by ext v; simp
    rw [this, card_singleton]; exact hK
  · have : (univ ×ˢ univ : Finset (V × V)).filter
        (fun p => G.Adj p.1 p.2 ∧ id p.1 ≠ id p.2 ∧ ¬ (p.1 ∈ univ ∧ p.2 ∈ univ)) = ∅ := by
      ext p; simp
    simp [peelWeight]

omit [Fintype V] in
/-- Pointwise bookkeeping of one peeling step. -/
theorem peel_step_pointwise {H S : Finset V} {f : V → V} {s₀ : V} (hS : S ⊆ H) (hs₀ : s₀ ∈ S)
    (hfH : ∀ v ∈ H, f v = v) (hfout : ∀ v ∉ H, f v ∉ H) (u w : V) :
    ((if u ∈ S then s₀ else f u) ≠ (if w ∈ S then s₀ else f w) ∧ ¬ (u ∈ H \ S ∧ w ∈ H \ S)) ↔
      (f u ≠ f w ∧ ¬ (u ∈ H ∧ w ∈ H)) ∨ (u ∈ S ∧ w ∈ H \ S) ∨ (u ∈ H \ S ∧ w ∈ S) := by
  have hs₀H : s₀ ∈ H := hS hs₀
  have key : ∀ x, (x ∈ S ∧ x ∈ H ∧ f x = x) ∨ (x ∉ S ∧ x ∈ H ∧ f x = x) ∨
      (x ∉ S ∧ x ∉ H ∧ f x ∉ H) := by
    intro x
    by_cases hx : x ∈ S
    · exact Or.inl ⟨hx, hS hx, hfH x (hS hx)⟩
    · by_cases hxH : x ∈ H
      · exact Or.inr (Or.inl ⟨hx, hxH, hfH x hxH⟩)
      · exact Or.inr (Or.inr ⟨hx, hxH, hfout x hxH⟩)
  rcases key u with ⟨hu, huH, hfu⟩ | ⟨hu, huH, hfu⟩ | ⟨hu, huH, hfu⟩ <;>
  rcases key w with ⟨hw, hwH, hfw⟩ | ⟨hw, hwH, hfw⟩ | ⟨hw, hwH, hfw⟩ <;>
  simp only [hu, hw, huH, hwH, hfu, hfw, ↓reduceIte, mem_sdiff, not_true, not_false_eq_true,
    and_true, and_false, or_false, false_or, ne_eq]
  all_goals first
    | exact iff_true_intro (by rintro rfl; contradiction)
    | exact ⟨fun _ h => hfw (h ▸ huH), fun _ h => hfw (h ▸ hs₀H)⟩
    | exact ⟨fun _ h => hfu (h ▸ hwH), fun _ h => hfu (h ▸ hs₀H)⟩

/-- One peeling step: removing a nonempty `S ⊆ H` with `|S| ≤ K` and fewer than `a|S|/2` edges to
`H \ S` preserves the invariant. The new part `S` gets the label `s₀ ∈ S`. -/
theorem PeelInvariant.step {K : ℕ} {a : ℝ} {H S : Finset V} (hinv : PeelInvariant G K a H)
    (hS : S ⊆ H) (hne : S.Nonempty) (hSK : #S ≤ K)
    (hlt : 2 * (edgesBetween G S (H \ S) : ℝ) < a * #S) : PeelInvariant G K a (H \ S) := by
  obtain ⟨f, hadm, hfH, hfout, hw⟩ := hinv
  obtain ⟨s₀, hs₀⟩ := hne
  set f' : V → V := fun v => if v ∈ S then s₀ else f v with hf'
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = s₀
    · subst hi
      calc #(univ.filter (fun v => f' v = i)) ≤ #S := card_le_card (by
            intro v hv
            rw [mem_filter] at hv
            by_contra hvS
            have h2 : f v = i := by simpa [f', hvS] using hv.2
            by_cases hvH : v ∈ H
            · rw [hfH v hvH] at h2; exact hvS (h2 ▸ hs₀)
            · exact hfout v hvH (h2 ▸ hS hs₀))
        _ ≤ K := hSK
    · calc #(univ.filter (fun v => f' v = i)) ≤ #(univ.filter (fun v => f v = i)) :=
            card_le_card (by
              intro v hv
              rw [mem_filter] at hv ⊢
              refine ⟨mem_univ v, ?_⟩
              by_cases hvS : v ∈ S
              · exact absurd (by simpa [f', hvS] using hv.2 : s₀ = i) (Ne.symm hi)
              · simpa [f', hvS] using hv.2)
        _ ≤ K := hadm i
  · intro v hv
    rw [mem_sdiff] at hv
    simp [f', hv.2, hfH v hv.1]
  · intro v hv
    by_cases hvS : v ∈ S
    · simp [f', hvS, hs₀]
    · have hvH : v ∉ H := fun h => hv (mem_sdiff.2 ⟨h, hvS⟩)
      simp only [f', hvS, ↓reduceIte]
      exact fun h => hfout v hvH (mem_sdiff.1 h).1
  · have hcount : peelWeight G f' (H \ S) =
        peelWeight G f H + edgesBetween G S (H \ S) + edgesBetween G (H \ S) S := by
      unfold peelWeight edgesBetween
      have hset : (univ ×ˢ univ : Finset (V × V)).filter
            (fun p => G.Adj p.1 p.2 ∧ f' p.1 ≠ f' p.2 ∧ ¬ (p.1 ∈ H \ S ∧ p.2 ∈ H \ S)) =
          ((univ ×ˢ univ : Finset (V × V)).filter
            (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2 ∧ ¬ (p.1 ∈ H ∧ p.2 ∈ H)) ∪
            (S ×ˢ (H \ S)).filter (fun p => G.Adj p.1 p.2)) ∪
          ((H \ S) ×ˢ S).filter (fun p => G.Adj p.1 p.2) := by
        ext ⟨u, w⟩
        have hpt := peel_step_pointwise hS hs₀ hfH hfout u w
        simp only [hf'] at hpt ⊢
        simp only [mem_filter, mem_union, mem_product, mem_univ, true_and]
        tauto
      rw [hset, card_union_of_disjoint, card_union_of_disjoint]
      · rw [disjoint_left]
        rintro ⟨u, w⟩ h1 h2
        rw [mem_filter] at h1 h2
        rw [mem_product] at h2
        exact h1.2.2.2 ⟨hS h2.1.1, (mem_sdiff.1 h2.1.2).1⟩
      · rw [disjoint_union_left, disjoint_left, disjoint_left]
        constructor
        · rintro ⟨u, w⟩ h1 h2
          rw [mem_filter] at h1 h2
          rw [mem_product] at h2
          exact h1.2.2.2 ⟨(mem_sdiff.1 h2.1.1).1, hS h2.1.2⟩
        · rintro ⟨u, w⟩ h1 h2
          rw [mem_filter, mem_product] at h1 h2
          exact (mem_sdiff.1 h2.1.1).2 h1.1.1
    have hcompl : #(H \ S)ᶜ = #Hᶜ + #S := by
      have h1 := card_sdiff_add_card_eq_card hS
      have h2 := card_le_univ H
      rw [card_compl, card_compl]
      omega
    rw [hcount, edgesBetween_comm (H \ S) S, hcompl]
    push_cast
    linarith

/-- The peeling terminates: some `H` satisfies the invariant and admits no further step. -/
theorem exists_peelInvariant_peelStable {K : ℕ} (hK : 1 ≤ K) (a : ℝ) :
    ∃ H : Finset V, PeelInvariant G K a H ∧ PeelStable G K a H := by
  suffices h : ∀ n, ∀ H : Finset V, #H = n → PeelInvariant G K a H →
      ∃ H' : Finset V, PeelInvariant G K a H' ∧ PeelStable G K a H' from
    h _ univ rfl (peelInvariant_univ hK a)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hn hH
    by_cases hst : PeelStable G K a H
    · exact ⟨H, hH, hst⟩
    · simp only [PeelStable, not_forall, not_le] at hst
      obtain ⟨S, hSH, hSne, hSK, hlt⟩ := hst
      exact ih #(H \ S) (hn ▸ card_lt_card (sdiff_ssubset hSH hSne)) _ rfl
        (hH.step hSH hSne hSK hlt)

/-- The counting of the paper: the peeled parts and the singletons of `H` form an admissible
partition with at most `a(n - |H|)/2 + D|H|/2` crossing edges, so `a n ≤ D |H|`. -/
theorem PeelInvariant.card_bound {K D : ℕ} {a : ℝ} {H : Finset V} (ha : 0 ≤ a)
    (hD : ∀ v, G.degree v ≤ D) (hcut : CutHypothesis G K a) (hinv : PeelInvariant G K a H) :
    a * Fintype.card V ≤ D * #H := by
  obtain ⟨f, hadm, hfH, -, hw⟩ := hinv
  have hc := hcut f hadm
  have h2 := two_mul_card_crossingEdges (G := G) f
  set X := (univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2)
  have hsplit := card_filter_add_card_filter_not (s := X) (fun p => p.1 ∈ H ∧ p.2 ∈ H)
  have hneg : X.filter (fun p => ¬ (p.1 ∈ H ∧ p.2 ∈ H)) =
      (univ ×ˢ univ : Finset (V × V)).filter
        (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2 ∧ ¬ (p.1 ∈ H ∧ p.2 ∈ H)) := by
    rw [filter_filter]
    simp only [and_assoc]
  have hin : #(X.filter (fun p => p.1 ∈ H ∧ p.2 ∈ H)) ≤ edgesBetween G H H := by
    apply card_le_card
    rintro ⟨u, w⟩ hp
    simp only [X, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, hp.1.1⟩
  have hHH := edgesBetween_le hD H H
  rw [hneg] at hsplit
  have hcompl := card_add_card_compl H
  have hn : (Fintype.card V : ℝ) = #H + #Hᶜ := by exact_mod_cast hcompl.symm
  have hsplitR : (#X : ℝ) = #(X.filter (fun p => p.1 ∈ H ∧ p.2 ∈ H)) + peelWeight G f H := by
    exact_mod_cast hsplit.symm
  have h2R : 2 * (#(crossingEdges G f) : ℝ) = #X := by exact_mod_cast h2
  have hinR : (#(X.filter (fun p => p.1 ∈ H ∧ p.2 ∈ H)) : ℝ) ≤ D * #H := by
    exact_mod_cast hin.trans hHH
  have haH : 0 ≤ a * #H := mul_nonneg ha (Nat.cast_nonneg _)
  rw [hn] at hc ⊢
  nlinarith

/-- From the stopping condition to eq. (12): if every nonempty `S ⊆ H`, `|S| ≤ K`, has at least
`a|S|/2` edges to `H \ S`, then `|B_1^H(S)| ≥ (1 + a/(2D))|S|`. -/
theorem PeelStable.expansion {K D : ℕ} {a : ℝ} {H : Finset V} (hD : ∀ v, G.degree v ≤ D)
    (hst : PeelStable G K a H) : Expansion12 G H K (a / (2 * D)) := by
  intro S hS hSK
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set T := (H \ S).filter (fun w => ∃ u ∈ S, G.Adj u w) with hT
  have hball : ball (restrict G H) 1 S = S ∪ T := by
    ext v
    rw [ball_one, mem_nbhd, mem_union, hT, mem_filter, mem_sdiff]
    constructor
    · rintro (hv | ⟨u, hu, huv, -, hvH⟩)
      · exact Or.inl hv
      · by_cases hvS : v ∈ S
        · exact Or.inl hvS
        · exact Or.inr ⟨⟨hvH, hvS⟩, u, hu, huv⟩
    · rintro (hv | ⟨⟨hvH, -⟩, u, hu, huv⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨u, hu, huv, hS hu, hvH⟩
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro v hvS hvT
    rw [hT, mem_filter, mem_sdiff] at hvT
    exact hvT.1.2 hvS
  have hcard : #(ball (restrict G H) 1 S) = #S + #T := by
    rw [hball, card_union_of_disjoint hdisj]
  have he : edgesBetween G S (H \ S) ≤ edgesBetween G S T := by
    apply card_le_card
    rintro ⟨u, w⟩ hp
    simp only [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    rw [hT, mem_filter]
    exact ⟨hp.1.2, u, hp.1.1, hp.2⟩
  have heT : edgesBetween G S T ≤ D * #T := by
    rw [edgesBetween_comm]; exact edgesBetween_le hD T S
  have hmain := hst S hS hne hSK
  have hmainR : a * #S ≤ 2 * (D * #T : ℝ) := by
    have : (edgesBetween G S (H \ S) : ℝ) ≤ D * #T := by exact_mod_cast he.trans heT
    linarith
  rw [hcard]
  push_cast
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · simp [hD0]
  · have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
    have : a / (2 * D) * #S ≤ #T := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    linarith

/-- Every connected component of `G[H]` has more than `K` vertices: a component of size at most `K`
has no edge to the rest of `H` and could be peeled. -/
theorem PeelStable.card_component {K : ℕ} {a : ℝ} {H : Finset V} (ha : 0 < a)
    (hst : PeelStable G K a H) {v : V} (hv : v ∈ H) :
    K < #(univ.filter ((restrict G H).Reachable v)) := by
  set C := univ.filter ((restrict G H).Reachable v) with hC
  by_contra hle
  push Not at hle
  have hCH : C ⊆ H := by
    intro w hw
    rw [hC, mem_filter] at hw
    obtain ⟨p⟩ := hw.2
    exact support_subset_of_restrict p hv w p.end_mem_support
  have hvC : v ∈ C := by rw [hC, mem_filter]; exact ⟨mem_univ v, SimpleGraph.Reachable.refl v⟩
  have h := hst C hCH ⟨v, hvC⟩ hle
  have h0 : edgesBetween G C (H \ C) = 0 := by
    unfold edgesBetween
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨u, w⟩ hp hadj
    rw [mem_product, mem_sdiff] at hp
    apply hp.2.2
    have hu := hp.1
    rw [hC, mem_filter] at hu ⊢
    exact ⟨mem_univ w, hu.2.trans (SimpleGraph.Adj.reachable ⟨hadj, hCH hp.1, hp.2.1⟩)⟩
  rw [h0] at h
  have hCpos : (0 : ℝ) < #C := by exact_mod_cast card_pos.2 ⟨v, hvC⟩
  have : 0 < a * #C := mul_pos ha hCpos
  simp at h
  linarith

end Peeling

section Main

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Eq. (12) of `arrow.tex`.** Suppose `a_K(G) ≥ a` with `a > 0`, `K ≥ 1`, and all degrees at
most `D`. Then there is a vertex set `H` with `a n ≤ D |H|` (i.e. `|H| ≥ a n / D`) such that every
`S ⊆ H` with `|S| ≤ K` satisfies `|B_1(S)| ≥ (1 + γ)|S|` with `γ = a/(2D)`, balls in the induced
subgraph on `H`, and every connected component of the induced subgraph on `H` has more than `K`
vertices. -/
theorem exists_expanding_region {K D : ℕ} {a : ℝ} (hD : ∀ v, G.degree v ≤ D) (hK : 1 ≤ K)
    (ha : 0 < a) (hcut : CutHypothesis G K a) :
    ∃ H : Finset V, a * Fintype.card V ≤ D * #H ∧ Expansion12 G H K (a / (2 * D)) ∧
      ∀ v ∈ H, K < #(univ.filter ((restrict G H).Reachable v)) := by
  obtain ⟨H, hinv, hst⟩ := exists_peelInvariant_peelStable (G := G) hK a
  exact ⟨H, hinv.card_bound ha.le hD hcut, hst.expansion hD, fun v hv => hst.card_component ha hv⟩

end Main

end Peel
end Irrev
