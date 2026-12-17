import IrrevCapUpperChain

/-! # Removing small regions with few outgoing edges: Lemma 2, eqs. (8)–(9)

Section "Removing small regions with few outgoing edges" of `capacity.tex`. Fix `a ≥ 0` and
`k ≥ 1`. As long as possible, remove a nonempty set `F` of at most `k` sites with fewer than
`a |F|` edges to the rest of the current graph; `S` is the remainder.

* `IsRemoval G a k c S`: the outcome, as a labelling `c : V → V` whose fibres (`block c i`) are
  the removed parts and the remainder: `S` satisfies the constraint of (4) (so
  `|S| ≤ n s_{a,k}(G)`), `S` is one part, the other parts have at most `k` sites, and at most
  `a (n - |S|) ≤ a n` edges cross the partition.
* `exists_removal`: the removal process terminates in such a partition (the peeling of the first
  wave, `Peel.exists_peelInvariant_peelStable`, run at threshold `2a`).
* Sites: `boundary G R c` (`B`, the discarded sites, `b = numBoundary G R c`), `remInterior`
  (`L = I_S`), `keptInterior` (`I = ⋃_j I_{F_j}`), `missing = Iᶜ` (`M = B ∪ L`).
* `lemma2`: **Lemma 2 / eq. (8)**: `b ≤ 2 (D+1)^R a n` and `V = B ⊔ L ⊔ ⋃_j I_{F_j}`;
  `card_missing_le`: `|M| ≤ (s_{a,k}(G) + 2 (D+1)^R a) n`.
* Eq. (9): `blockLik_eq_kept_mul_rem` (the interiors are conditionally independent given `x`),
  `outProb_keptInterior` (the factor of `I` is the product of the factors of the removed parts),
  `pData_localData_of_card` and `keptLik_localData` (each factor `P_x(y_{I_{F_j}})` is computed
  from the panel `J_{F_j}`, `|F_j| ≤ k`), and
  `pow_mul_blockLik_le_kernel`/`kernel_le_pow_mul_blockLik`
  (the last factor lies between `p^b` and `(1-p)^b`).
-/

noncomputable section

namespace Irrev.Cap.Upper

open Finset Irrev Irrev.Positive

variable {V : Type*} [Fintype V] [DecidableEq V]

section Removal

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The partition produced by the removal process: `c` labels the parts, `S` is the remainder. -/
structure IsRemoval (a : ℝ) (k : ℕ) (c : V → V) (S : Finset V) : Prop where
  /-- No further removal is possible: `S` satisfies the constraint of (4). -/
  expands : ExpandsInside G a k S
  /-- The remainder is one part. -/
  single : ∀ u ∈ S, ∀ v ∈ S, c u = c v
  /-- The part of a site of `S` is contained in `S`. -/
  closed : ∀ u ∈ S, ∀ v, c v = c u → v ∈ S
  /-- Removed parts have at most `k` sites. -/
  small : ∀ v ∉ S, #(block c (c v)) ≤ k
  /-- At most `a (n - |S|)` edges join different parts. -/
  cut : (#(cutEdges G c) : ℝ) ≤ a * (Fintype.card V - #S)

variable {G}

omit [Fintype V] [DecidableRel G.Adj] in
theorem crossing_iff {H : Finset V} {f : V → V} {h₀ : V} (hh₀ : h₀ ∈ H)
    (hfH : ∀ v ∈ H, f v = v) (hfout : ∀ v ∉ H, f v ∉ H) (u w : V) :
    ((if u ∈ H then h₀ else f u) ≠ (if w ∈ H then h₀ else f w)) ↔
      (f u ≠ f w ∧ ¬ (u ∈ H ∧ w ∈ H)) := by
  by_cases hu : u ∈ H <;> by_cases hw : w ∈ H
  · simp [hu, hw]
  · have h1 : h₀ ≠ f w := fun h => hfout w hw (by rw [← h]; exact hh₀)
    have h2 : u ≠ f w := fun h => hfout w hw (by rw [← h]; exact hu)
    simp [hu, hw, hfH u hu, h1, h2]
  · have h1 : f u ≠ h₀ := fun h => hfout u hu (by rw [h]; exact hh₀)
    have h2 : f u ≠ w := fun h => hfout u hu (by rw [h]; exact hw)
    simp [hu, hw, hfH w hw, h1, h2]
  · simp [hu, hw]

/-- The removal process terminates (Section "Removing small regions with few outgoing edges"). -/
theorem exists_removal (a : ℝ) {k : ℕ} (hk : 1 ≤ k) : ∃ c S, IsRemoval G a k c S := by
  obtain ⟨H, ⟨f, hadm, hfH, hfout, hw⟩, hst⟩ :=
    Peel.exists_peelInvariant_peelStable (G := G) hk (2 * a)
  have hexp : ExpandsInside G a k H := by
    intro F hF h1 hFk
    have := hst F hF (card_pos.1 (by omega)) hFk
    linarith
  have hsmall_f : ∀ i, #(block f i) ≤ k := fun i => hadm i
  rcases H.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
  · refine ⟨f, ∅, ⟨hexp, by simp, by simp, fun v _ => hsmall_f _, ?_⟩⟩
    have h2 := Peel.two_mul_card_crossingEdges (G := G) f
    have hpw : Peel.peelWeight G f ∅ =
        #((univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ f p.1 ≠ f p.2)) := by
      unfold Peel.peelWeight; simp
    have hcr : Peel.crossingEdges G f = cutEdges G f := rfl
    rw [hcr, ← hpw] at h2
    have h2' : (2 * #(cutEdges G f) : ℝ) = Peel.peelWeight G f ∅ := by exact_mod_cast h2
    simp only [compl_empty, card_univ] at hw
    simp only [card_empty, Nat.cast_zero, sub_zero]
    linarith
  · set c : V → V := fun v => if v ∈ H then h₀ else f v with hc
    refine ⟨c, H, ⟨hexp, ?_, ?_, ?_, ?_⟩⟩
    · intro u hu v hv; simp [c, hu, hv]
    · intro u hu v hvu
      by_contra hv
      simp only [c, hu, hv, ite_true, ite_false] at hvu
      exact hfout v hv (hvu ▸ hh₀)
    · intro v hv
      refine le_trans (card_le_card ?_) (hsmall_f (f v))
      intro w hw
      rw [mem_block] at hw ⊢
      simp only [c, hv, ite_false] at hw
      by_cases hwH : w ∈ H
      · simp only [hwH, ite_true] at hw
        exact absurd (hw ▸ hh₀) (hfout v hv)
      · simpa [hwH] using hw
    · have h2 := Peel.two_mul_card_crossingEdges (G := G) c
      have hcr : Peel.crossingEdges G c = cutEdges G c := rfl
      have hpw : Peel.peelWeight G f H =
          #((univ ×ˢ univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ c p.1 ≠ c p.2)) := by
        unfold Peel.peelWeight
        congr 1
        ext ⟨u, w⟩
        simp only [mem_filter, mem_product, mem_univ, true_and, c]
        rw [crossing_iff hh₀ hfH hfout u w]
      rw [hcr, ← hpw] at h2
      have h2' : (2 * #(cutEdges G c) : ℝ) = Peel.peelWeight G f H := by exact_mod_cast h2
      have hcompl : (#Hᶜ : ℝ) = Fintype.card V - #H := by
        rw [card_compl]; push_cast [card_le_univ H]; ring
      rw [hcompl] at hw
      linarith

end Removal

/-! ## The sites of Lemma 2 -/

section Sites

variable (G : SimpleGraph V) (R : ℕ) (c : V → V) (S : Finset V)

/-- The labels of the removed parts: blocks disjoint from the remainder. -/
def smallLabels : Finset V := univ.filter fun i => Disjoint (block c i) S

/-- `I = ⋃_j I_{F_j}`: the retained interiors of the removed parts. -/
def keptInterior : Finset V := (smallLabels c S).biUnion (interior G R c)

/-- `L = I_S`: the interior of the remainder. -/
def remInterior : Finset V := (smallLabels c S)ᶜ.biUnion (interior G R c)

/-- `M = V \ I = B ∪ L`: the missing region. -/
def missing : Finset V := (keptInterior G R c S)ᶜ

variable {G R c S}

theorem mem_keptInterior {v : V} :
    v ∈ keptInterior G R c S ↔ v ∈ interiorAll G R c ∧ c v ∈ smallLabels c S := by
  unfold keptInterior
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, hi, hv⟩
    obtain ⟨hci, hb⟩ := mem_interior.1 hv
    subst hci
    exact ⟨mem_interiorAll.2 hb, hi⟩
  · rintro ⟨hv, hi⟩
    exact ⟨c v, hi, mem_interior.2 ⟨rfl, mem_interiorAll.1 hv⟩⟩

theorem mem_remInterior {v : V} :
    v ∈ remInterior G R c S ↔ v ∈ interiorAll G R c ∧ c v ∉ smallLabels c S := by
  unfold remInterior
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, hi, hv⟩
    obtain ⟨hci, hb⟩ := mem_interior.1 hv
    subst hci
    exact ⟨mem_interiorAll.2 hb, mem_compl.1 hi⟩
  · rintro ⟨hv, hi⟩
    exact ⟨c v, mem_compl.2 hi, mem_interior.2 ⟨rfl, mem_interiorAll.1 hv⟩⟩

/-- Eq. (8): `V = B ⊔ L ⊔ ⋃_j I_{F_j}`. -/
theorem sites_partition :
    Disjoint (boundary G R c) (remInterior G R c S) ∧
      Disjoint (boundary G R c) (keptInterior G R c S) ∧
      Disjoint (remInterior G R c S) (keptInterior G R c S) ∧
      boundary G R c ∪ remInterior G R c S ∪ keptInterior G R c S = univ := by
  have hb : ∀ v, v ∈ boundary G R c ↔ v ∉ interiorAll G R c := by
    intro v; simp [boundary, interiorAll]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]; intro v h1 h2
    exact (hb v).1 h1 (mem_remInterior.1 h2).1
  · rw [disjoint_left]; intro v h1 h2
    exact (hb v).1 h1 (mem_keptInterior.1 h2).1
  · rw [disjoint_left]; intro v h1 h2
    exact (mem_remInterior.1 h1).2 (mem_keptInterior.1 h2).2
  · ext v
    simp only [mem_union, mem_univ, iff_true, hb, mem_remInterior, mem_keptInterior]
    tauto

theorem missing_subset :
    missing G R c S ⊆ boundary G R c ∪ remInterior G R c S := by
  intro v hv
  have h := (sites_partition (G := G) (R := R) (c := c) (S := S)).2.2.2
  have hv' : v ∈ boundary G R c ∪ remInterior G R c S ∪ keptInterior G R c S := h ▸ mem_univ v
  simp only [missing, mem_compl] at hv
  rcases mem_union.1 hv' with h1 | h1
  · exact h1
  · exact absurd h1 hv

theorem disjoint_kept_rem : Disjoint (keptInterior G R c S) (remInterior G R c S) :=
  (sites_partition (G := G) (R := R) (c := c) (S := S)).2.2.1.symm

theorem keptInterior_union_remInterior :
    keptInterior G R c S ∪ remInterior G R c S = interiorAll G R c := by
  ext v
  simp only [mem_union, mem_keptInterior, mem_remInterior]
  tauto

variable [DecidableRel G.Adj] {a : ℝ} {k : ℕ}

theorem remInterior_subset (h : IsRemoval G a k c S) : remInterior G R c S ⊆ S := by
  intro v hv
  obtain ⟨-, hi⟩ := mem_remInterior.1 hv
  simp only [smallLabels, mem_filter, mem_univ, true_and, not_disjoint_iff] at hi
  obtain ⟨u, hu, huS⟩ := hi
  exact h.closed u huS v (mem_block.1 hu).symm

theorem card_block_small (h : IsRemoval G a k c S) {i : V} (hi : i ∈ smallLabels c S) :
    #(block c i) ≤ k := by
  rcases (block c i).eq_empty_or_nonempty with he | ⟨v, hv⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  · simp only [smallLabels, mem_filter, mem_univ, true_and] at hi
    have hvS : v ∉ S := disjoint_left.1 hi hv
    have := h.small v hvS
    rwa [mem_block.1 hv] at this

/-- `|M| ≤ b + |S|`. -/
theorem card_missing_le_boundary (h : IsRemoval G a k c S) :
    #(missing G R c S) ≤ numBoundary G R c + #S := by
  refine (card_le_card missing_subset).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left (card_le_card (remInterior_subset h)) _

/-- **Lemma 2, eq. (8)**: `b ≤ 2 (D+1)^R a n`. -/
theorem numBoundary_le_of_removal {D : ℕ} (hD : MaxDegreeLE G D) (ha : 0 ≤ a)
    (h : IsRemoval G a k c S) : (numBoundary G R c : ℝ) ≤ 2 * (D + 1) ^ R * a * Fintype.card V := by
  have h1 : (numBoundary G R c : ℝ) ≤ 2 * (D + 1) ^ R * #(cutEdges G c) := by
    exact_mod_cast numBoundary_le hD R c
  have h2 : (#(cutEdges G c) : ℝ) ≤ a * Fintype.card V := by
    have := h.cut
    have : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
    nlinarith
  have h3 : (0 : ℝ) ≤ 2 * (D + 1) ^ R := by positivity
  calc (numBoundary G R c : ℝ) ≤ 2 * (D + 1) ^ R * #(cutEdges G c) := h1
    _ ≤ 2 * (D + 1) ^ R * (a * Fintype.card V) := mul_le_mul_of_nonneg_left h2 h3
    _ = 2 * (D + 1) ^ R * a * Fintype.card V := by ring

/-- `|M| ≤ (s_{a,k}(G) + 2 (D+1)^R a) n`. -/
theorem card_missing_le {D : ℕ} (hD : MaxDegreeLE G D) (ha : 0 ≤ a) (h : IsRemoval G a k c S) :
    (#(missing G R c S) : ℝ) ≤ (sFrac G a k + 2 * (D + 1) ^ R * a) * Fintype.card V := by
  have h1 : (#(missing G R c S) : ℝ) ≤ numBoundary G R c + #S := by
    exact_mod_cast card_missing_le_boundary h
  have h2 := numBoundary_le_of_removal (R := R) hD ha h
  have h3 := card_le_sFrac_mul h.expands
  nlinarith

/-- **Lemma 2.** The removal partition exists; it discards `b ≤ 2 (D+1)^R a n` sites, the remainder
has at most `n s_{a,k}(G)` sites, and `V = B ⊔ L ⊔ ⋃_j I_{F_j}`. -/
theorem lemma2 {D : ℕ} (hD : MaxDegreeLE G D) (ha : 0 ≤ a) (hk : 1 ≤ k) (R : ℕ) :
    ∃ c S, IsRemoval G a k c S ∧ (#S : ℝ) ≤ sFrac G a k * Fintype.card V ∧
      (numBoundary G R c : ℝ) ≤ 2 * (D + 1) ^ R * a * Fintype.card V ∧
      Disjoint (boundary G R c) (remInterior G R c S) ∧
      Disjoint (boundary G R c) (keptInterior G R c S) ∧
      Disjoint (remInterior G R c S) (keptInterior G R c S) ∧
      boundary G R c ∪ remInterior G R c S ∪ keptInterior G R c S = univ := by
  obtain ⟨c, S, h⟩ := exists_removal (G := G) a hk
  exact ⟨c, S, h, card_le_sFrac_mul h.expands, numBoundary_le_of_removal hD ha h, sites_partition⟩

end Sites

/-! ## Eq. (9): independent interiors -/

section Factor

variable {G : SimpleGraph V} {R : ℕ} (T : LocalDynamics G R) (c : V → V)

theorem agree_biUnion_iff {s : Finset V} {y z : Config V} :
    Agree (s.biUnion (interior G R c)) y z ↔ ∀ i ∈ s, Agree (interior G R c i) y z := by
  constructor
  · intro h i hi v hv
    exact h v (mem_biUnion.2 ⟨i, hi, hv⟩)
  · intro h v hv
    obtain ⟨i, hi, hv⟩ := mem_biUnion.1 hv
    exact h i hi v hv

/-- The outputs on the interiors of the blocks with labels in `s` are conditionally independent
given the input. -/
theorem outProb_biUnion (s : Finset V) (x y : Config V) :
    outProb T x (s.biUnion (interior G R c)) y = ∏ i ∈ s, outProb T x (interior G R c i) y := by
  unfold outProb
  have hprod : ∀ u : V → T.W,
      (if Agree (s.biUnion (interior G R c)) (T.out x u) y then (1 : ℝ) else 0) =
        ∏ i ∈ s, if Agree (interior G R c i) (T.out x u) y then (1 : ℝ) else 0 := by
    intro u
    rw [prod_boole]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((agree_biUnion_iff c).1 h1) h2
    · exact absurd ((agree_biUnion_iff c).2 h2) h1
    · rfl
  simp only [hprod]
  exact expect_prod_blocks T c s _ fun i u u' h => interior_event_local T c x y i u u' h

/-- The factor of `I`: `P_x(y_I) = ∏_j P_x(y_{I_{F_j}})`. -/
theorem outProb_keptInterior (S : Finset V) (x y : Config V) :
    outProb T x (keptInterior G R c S) y =
      ∏ i ∈ smallLabels c S, outProb T x (interior G R c i) y :=
  outProb_biUnion T c _ x y

/-- Eq. (9), independence: `A(x, y) = P_x(y_I) P_x(y_L)`. -/
theorem blockLik_eq_kept_mul_rem (S : Finset V) (x y : Config V) :
    blockLik T c x y =
      outProb T x (keptInterior G R c S) y * outProb T x (remInterior G R c S) y := by
  unfold blockLik keptInterior remInterior
  rw [outProb_biUnion, outProb_biUnion, prod_mul_prod_compl]

/-- The panel of a part with at most `k` sites is part of the local data at budget `k`. -/
theorem localData_block_of_card {P : Config V → Config V → ℝ} {π : Config V → ℝ} {k : ℕ}
    {i : V} (hk : #(block c i) ≤ k) :
    localData k P π (block c i) = panel (jointLaw P π) (block c i) := by
  funext x y
  simp [localData, hk]

/-- Each factor `P_x(y_{I_{F_j}})` is obtained by conditioning within the panel `J_{F_j}`. -/
theorem pData_localData_of_card {π : Config V → ℝ} (hπ : IsStationary T.kernel π)
    (hP : ∀ x y, 0 < T.kernel x y) {k : ℕ} {i : V} (hk : #(block c i) ≤ k) (x y : Config V) :
    pData G R c (localData k T.kernel π) i x y = outProb T x (interior G R c i) y := by
  unfold pData
  rw [localData_block_of_card c hk]
  exact condOfPanel_panel T hπ hP c i x y

variable (G R) in
/-- The panel estimate of `P_x(y_I)`: `∏_j` of the interior laws read from the panels `J_{F_j}`. -/
def keptLik (S : Finset V) (D : LocalData V) (x y : Config V) : ℝ :=
  ∏ i ∈ smallLabels c S, pData G R c D i x y

/-- On a system, the panel estimate is the exact `P_x(y_I)`. -/
theorem keptLik_localData [DecidableRel G.Adj] {a : ℝ} {k : ℕ} {S : Finset V}
    (h : IsRemoval G a k c S) {π : Config V → ℝ} (hπ : IsStationary T.kernel π)
    (hP : ∀ x y, 0 < T.kernel x y) (x y : Config V) :
    keptLik G R c S (localData k T.kernel π) x y = cylMass T.kernel x (keptInterior G R c S) y := by
  rw [cylMass_kernel, outProb_keptInterior]
  unfold keptLik
  exact prod_congr rfl fun i hi => pData_localData_of_card T c hπ hP (card_block_small h hi) x y

/-- The last factor of (9) is at most `(1-p)^b`: `P(y | x) ≤ (1-η)^b A(x, y)`. -/
theorem kernel_le_pow_mul_blockLik {η : ℝ} (hη : NoiseBound η T.kernel) (hη1 : η ≤ 1)
    (x y : Config V) : T.kernel x y ≤ (1 - η) ^ numBoundary G R c * blockLik T c x y := by
  rw [blockLik_eq_cylMass, ← cylMass_univ (P := T.kernel) x y, ← interiorAll_union_boundary]
  exact cylMass_union_le hη hη1 x _ disjoint_interiorAll_boundary y

end Factor

end Irrev.Cap.Upper
