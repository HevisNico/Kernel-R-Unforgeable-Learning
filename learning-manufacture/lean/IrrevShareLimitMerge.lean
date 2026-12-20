import IrrevCapQuant

/-!
# Merging the removed blocks when `K = k`

"When does shared randomness change what a graph can hide?", section "What the panels still
determine":

> When `K = k` we may first merge removed blocks as long as two fit in `k` sites, then take
> interiors. This cannot increase the cut. For `r` resulting blocks, `(r - 1)_+ ≤ 2n/k` since at
> most one block can have size at most `k/2`.

The removal partition of Lemma 2 of the base paper is `Upper.IsRemoval G a k c S`: the fibres of
`c : V → V` are the parts, `S` is the remainder. Labels with an empty fibre are harmless for the
partition but are counted by `Upper.smallLabels c S` (every unused label has an empty block, which
is disjoint from `S`), so `#(smallLabels c S) ≥ n - 1` always. The number `r` of removed blocks
of the paper is the number of labels with a nonempty block disjoint from `S`, `keptLabels c S`.

Merging the blocks of two such labels `i ≠ j` (`mergeLab c i j` relabels the block of `j` by `i`)
keeps `S`, keeps every part of at most `k` sites when the two blocks together have at most `k`
sites, and can only remove cut edges (`cutEdges_comp_subset`), so the result is again a removal
partition (`isRemoval_mergeLab`) with one block fewer. Repeating while possible gives a partition
in which any two removed blocks have more than `k` sites together (`IsMerged`); then at most one
block has at most `k/2` sites, and `(r - 1) k ≤ 2n`.

## Definitions
* `keptLabels c S`: the labels of the nonempty removed blocks, `r = #(keptLabels c S)`.
* `mergeLab c i j`: the labelling where the block of `j` joins the block of `i`.
* `IsMerged k c S`: any two distinct removed blocks have more than `k` sites together.

## Main results
* `keptInterior_eq`: the retained interiors are those of the nonempty removed blocks.
* `isRemoval_mergeLab`, `cutEdges_mergeLab_subset`, `keptLabels_mergeLab_subset`: one merge
  step keeps a removal partition, does not increase the cut and removes one block.
* `exists_merged`: every removal partition can be merged, without increasing the cut, into a
  merged removal partition with the same remainder.
* `card_keptLabels_mul_le`: for a merged partition, `(r - 1)_+ k ≤ 2n`.
* `lemma2_merged`: **(cut) with merging**: for `k ≥ 1` there is a removal partition at width `k`
  with `(r - 1)_+ ≤ 2n/k` and `|M| ≤ (s_{a,k}(G) + 2 (D+1)^R a) n`.
-/

noncomputable section

namespace Irrev.Share.Limit

open Finset Irrev Irrev.Positive Irrev.Cap Irrev.Cap.Upper

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The removed blocks -/

section Labels

variable (c : V → V) (S : Finset V)

/-- The labels of the nonempty removed blocks: `r = #(keptLabels c S)`. -/
def keptLabels : Finset V := (smallLabels c S).filter fun i => (block c i).Nonempty

variable {c S}

theorem mem_keptLabels {i : V} :
    i ∈ keptLabels c S ↔ Disjoint (block c i) S ∧ (block c i).Nonempty := by
  simp [keptLabels, smallLabels]

theorem keptLabels_subset : keptLabels c S ⊆ smallLabels c S := filter_subset _ _

/-- The retained interiors are those of the nonempty removed blocks. -/
theorem keptInterior_eq (G : SimpleGraph V) (R : ℕ) :
    keptInterior G R c S = (keptLabels c S).biUnion (interior G R c) := by
  ext v
  simp only [keptInterior, mem_biUnion, keptLabels, mem_filter]
  constructor
  · rintro ⟨i, hi, hv⟩
    exact ⟨i, ⟨hi, ⟨v, interior_subset_block i hv⟩⟩, hv⟩
  · rintro ⟨i, ⟨hi, -⟩, hv⟩
    exact ⟨i, hi, hv⟩

end Labels

/-! ## One merge step -/

section Merge

/-- The labelling in which the block of `j` joins the block of `i`. -/
def mergeLab (c : V → V) (i j : V) : V → V := fun v => if c v = j then i else c v

variable {c : V → V} {i j : V}

theorem block_mergeLab_self : block (mergeLab c i j) i = block c i ∪ block c j := by
  ext v
  simp only [mem_block, mergeLab, mem_union]
  split_ifs with h <;> simp [h]

theorem block_mergeLab_right (hij : i ≠ j) : block (mergeLab c i j) j = ∅ := by
  ext v
  simp only [mem_block, mergeLab, notMem_empty, iff_false]
  split_ifs with h
  · exact hij
  · exact h

theorem block_mergeLab_of_ne {l : V} (hli : l ≠ i) (hlj : l ≠ j) :
    block (mergeLab c i j) l = block c l := by
  ext v
  simp only [mem_block, mergeLab]
  split_ifs with h
  · rw [h]
    exact ⟨fun e => absurd e.symm hli, fun e => absurd e.symm hlj⟩
  · exact Iff.rfl

/-- Coarsening a labelling can only remove cut edges. -/
theorem cutEdges_comp_subset (G : SimpleGraph V) [DecidableRel G.Adj] (c f : V → V) :
    cutEdges G (f ∘ c) ⊆ cutEdges G c := by
  intro e he
  simp only [cutEdges, mem_filter] at he ⊢
  refine ⟨he.1, fun hd => he.2 ?_⟩
  induction e using Sym2.ind with
  | h u v =>
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Function.comp] at hd ⊢
    rw [hd]

/-- **Merging cannot increase the cut.** -/
theorem cutEdges_mergeLab_subset (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V)
    (i j : V) : cutEdges G (mergeLab c i j) ⊆ cutEdges G c :=
  cutEdges_comp_subset G c fun l => if l = j then i else l

variable {S : Finset V}

theorem ne_of_mem_keptLabels {u l : V} (hu : u ∈ S) (hl : l ∈ keptLabels c S) : c u ≠ l :=
  fun e => disjoint_left.1 (mem_keptLabels.1 hl).1 (mem_block.2 e) hu

/-- One merge step keeps a removal partition, when the two blocks fit in `k` sites. -/
theorem isRemoval_mergeLab {G : SimpleGraph V} [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (h : IsRemoval G a k c S) (hi : i ∈ keptLabels c S) (hj : j ∈ keptLabels c S)
    (hij : i ≠ j) (hk : #(block c i) + #(block c j) ≤ k) :
    IsRemoval G a k (mergeLab c i j) S where
  expands := h.expands
  single u hu v hv := by simp only [Limit.mergeLab, h.single u hu v hv]
  closed u hu v hv := by
    have hui := ne_of_mem_keptLabels hu hi
    have huj := ne_of_mem_keptLabels hu hj
    simp only [Limit.mergeLab, huj, ite_false] at hv
    split_ifs at hv with hvj
    · exact absurd hv.symm hui
    · exact h.closed u hu v hv
  small v hv := by
    by_cases hvij : c v = i ∨ c v = j
    · have e : Limit.mergeLab c i j v = i := by
        rcases hvij with e | e
        · simp [Limit.mergeLab, e, hij]
        · simp [Limit.mergeLab, e]
      rw [e, block_mergeLab_self]
      exact (card_union_le _ _).trans hk
    · push Not at hvij
      have e : Limit.mergeLab c i j v = c v := by simp [Limit.mergeLab, hvij.2]
      rw [e, block_mergeLab_of_ne hvij.1 hvij.2]
      exact h.small v hv
  cut := (Nat.cast_le.2 (card_le_card (cutEdges_mergeLab_subset G c i j))).trans h.cut

/-- One merge step removes the block of `j`. -/
theorem keptLabels_mergeLab_subset (hi : i ∈ keptLabels c S) (hij : i ≠ j) :
    keptLabels (mergeLab c i j) S ⊆ (keptLabels c S).erase j := by
  intro l hl
  rw [mem_keptLabels] at hl
  have hlj : l ≠ j := by
    rintro rfl
    rw [block_mergeLab_right hij] at hl
    exact not_nonempty_empty hl.2
  refine mem_erase.2 ⟨hlj, ?_⟩
  by_cases hli : l = i
  · exact hli ▸ hi
  · rw [block_mergeLab_of_ne hli hlj] at hl
    exact mem_keptLabels.2 hl

end Merge

/-! ## Merged partitions -/

section Merged

/-- A merged partition: any two distinct removed blocks have more than `k` sites together. -/
def IsMerged (k : ℕ) (c : V → V) (S : Finset V) : Prop :=
  ∀ i ∈ keptLabels c S, ∀ j ∈ keptLabels c S, i ≠ j → k < #(block c i) + #(block c j)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {a : ℝ} {k : ℕ}

/-- **Merging.** Every removal partition can be merged into a merged removal partition with the
same remainder, without increasing the cut. -/
theorem exists_merged {c : V → V} {S : Finset V} (h : IsRemoval G a k c S) :
    ∃ c', IsRemoval G a k c' S ∧ IsMerged k c' S ∧ #(cutEdges G c') ≤ #(cutEdges G c) := by
  induction hm : #(keptLabels c S) using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    by_cases hM : IsMerged k c S
    · exact ⟨c, h, hM, le_rfl⟩
    · simp only [IsMerged, not_forall, not_lt] at hM
      obtain ⟨i, hi, j, hj, hij, hle⟩ := hM
      have hlt : #(keptLabels (mergeLab c i j) S) < m := by
        rw [← hm]
        exact (card_le_card (keptLabels_mergeLab_subset hi hij)).trans_lt
          (card_erase_lt_of_mem hj)
      obtain ⟨c', h1, h2, h3⟩ := ih _ hlt (isRemoval_mergeLab h hi hj hij hle) rfl
      exact ⟨c', h1, h2, h3.trans (card_le_card (cutEdges_mergeLab_subset G c i j))⟩

/-- **At most one small block.** For a merged partition with `r` removed blocks,
`(r - 1)_+ k ≤ 2n`. -/
theorem card_keptLabels_mul_le {c : V → V} {S : Finset V} (hM : IsMerged k c S) :
    (#(keptLabels c S) - 1) * k ≤ 2 * Fintype.card V := by
  set L := keptLabels c S
  set A := L.filter fun i => 2 * #(block c i) ≤ k
  set B := L.filter fun i => ¬ 2 * #(block c i) ≤ k
  have hA : #A ≤ 1 := card_le_one.2 fun i hi j hj => by
    by_contra hij
    rw [mem_filter] at hi hj
    have := hM i hi.1 j hj.1 hij
    omega
  have hAB : #A + #B = #L := card_filter_add_card_filter_not _
  have h1 : ∑ _i ∈ B, (k + 1) ≤ ∑ i ∈ B, 2 * #(block c i) := sum_le_sum fun i hi => by
    rw [mem_filter] at hi
    omega
  have h2 : ∑ i ∈ B, #(block c i) ≤ ∑ i, #(block c i) := sum_le_sum_of_subset (subset_univ _)
  have h3 : Fintype.card V = ∑ i, #(block c i) :=
    card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)
  rw [sum_const, smul_eq_mul, ← mul_sum] at h1
  calc (#L - 1) * k ≤ #B * (k + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ k)
    _ ≤ 2 * Fintype.card V := by omega

/-- `(r - 1)_+ ≤ 2n/k` for a merged partition, `k ≥ 1`. -/
theorem card_keptLabels_le_div {c : V → V} {S : Finset V} (hM : IsMerged k c S) (hk : 1 ≤ k) :
    ((#(keptLabels c S) - 1 : ℕ) : ℝ) ≤ 2 * Fintype.card V / k := by
  have h := card_keptLabels_mul_le hM
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk']
  exact_mod_cast h

/-- **Eq. (cut) with merging.** For `a ≥ 0` and `k ≥ 1` there is a removal partition at width `k`
with `r` removed blocks and missing set `M` such that `(r - 1)_+ ≤ 2n/k` and
`|M| ≤ (s_{a,k}(G) + 2 (D+1)^R a) n`. -/
theorem lemma2_merged {D : ℕ} (hD : MaxDegreeLE G D) (ha : 0 ≤ a) (hk : 1 ≤ k) (R : ℕ) :
    ∃ c S, IsRemoval G a k c S ∧ IsMerged k c S ∧
      ((#(keptLabels c S) - 1 : ℕ) : ℝ) ≤ 2 * Fintype.card V / k ∧
      (#(missing G R c S) : ℝ) ≤ (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) * Fintype.card V := by
  obtain ⟨c₀, S, h₀⟩ := exists_removal (G := G) a hk
  obtain ⟨c, h, hM, -⟩ := exists_merged h₀
  refine ⟨c, S, h, hM, card_keptLabels_le_div hM hk, ?_⟩
  rw [← sFrac_eq_sAK]
  exact card_missing_le hD ha h

end Merged

end Irrev.Share.Limit
