import IrrevShareLimitMerge
import IrrevShareMixLemma3

/-!
# Lemma 3 with the number of nonempty removed blocks

"When does shared randomness change what a graph can hide?", sections "Marginals and their missing
dependence" and "Entropy and prediction bounds":

> `T_x = Σ_{j=2}^r I(Y_{I_j}; Y_{I_1}, …, Y_{I_{j-1}} | X = x) ≤ (r - 1)_+ H(S)`.   (total)
>
> **Lemma 3.** If `T_x ≤ T` uniformly, then both hidden memory and entropy-rate ambiguity per
> site are bounded by `(|M| C_1 + T)/n`.

`IrrevShareMixLemma3` proves Lemma 3 with `r = #(smallLabels c S)`, which counts every label of
`V` whose block is disjoint from the remainder `S`, including the labels of empty blocks, so that
`r ≥ n - 1` for every partition. Here `r` is the number of nonempty removed blocks,
`#(keptLabels c S)` (`IrrevShareLimitMerge`), as in the paper; after merging, `(r - 1)_+ ≤ 2n/k`.

The readings of the interiors are indexed by an arbitrary set `L` of labels (`readL`): given `x`
and `S = s` the interiors are independent (`Upper.outProb_biUnion`), so given `x` the readings
form a mixture over the signal of products over the blocks (`pushLaw_readL_mix`), and
`IrrevShareMixTotal` gives eq. (total) with `r = #L` (`entL_ge`). The blocks outside
`keptLabels` are empty and contribute nothing (`sum_smallLabels_ent`).

## Main results
* `readL`, `pushLaw_readL`, `exists_readL`, `pushLaw_readL_kernel`, `pushLaw_readL_mix`,
  `pushLaw_restr_mixL`: the readings of the interiors with labels in `L` and their law.
* `entL_ge`: eq. (total) at a fixed input for the interiors with labels in `L`.
* `keptEnt_ge_kept`, `keptEnt_avg_ge_kept`: eq. (total) for the retained interiors with
  `r = #(keptLabels c S)`.
* `mutualInfo_le_kept`, `condEntropy_gap_le_kept`: **Lemma 3** for mixtures of local dynamics.
* `memoryRate_le_kept`, `entropyRate_gap_le_kept`: **Lemma 3 for the shared model**: under any
  budget forcing `H(S) ≤ b`, `m_1 ≤ (C_1 |M| + (r-1)_+ b)/n` with coin records and
  `|h_1 - h_2| ≤ (C_1 |M| + (r-1)_+ b)/n` with identical panels.
-/

noncomputable section

namespace Irrev.Share.Limit

open Finset Real Irrev Irrev.Cap Irrev.Positive Irrev.Cap.Upper Irrev.Share.Mix

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Readings of the interiors with labels in a set -/

section Readings

variable (G : SimpleGraph V) (R : ℕ) (c : V → V) (L : Finset V)

/-- The readings of the interiors of the blocks with labels in `L`. -/
def readL (y : Config V) : {i // i ∈ L} → Config V := fun i => restr (interior G R c i) y

theorem readL_eq_iff {y y' : Config V} :
    readL G R c L y' = readL G R c L y ↔ Agree (L.biUnion (interior G R c)) y' y := by
  rw [agree_biUnion_iff, funext_iff, Subtype.forall]
  exact forall₂_congr fun i _ => restr_eq_iff

/-- The mass of a fibre of the readings is `Pr[Y_{I_L} = y_{I_L} | X = x]`. -/
theorem pushLaw_readL (P : Config V → Config V → ℝ) (x y : Config V) :
    pushLaw (readL G R c L) (P x) (readL G R c L y) =
      cylMass P x (L.biUnion (interior G R c)) y := by
  unfold pushLaw cylMass
  rw [sum_filter]
  exact sum_congr rfl fun y' _ => if_congr (readL_eq_iff G R c L) rfl rfl

/-- Readings of the interiors can be glued: the interiors are disjoint. -/
theorem exists_readL {z : {i // i ∈ L} → Config V}
    (hz : ∀ i : {i // i ∈ L}, ∃ y, restr (interior G R c i) y = z i) :
    ∃ y, readL G R c L y = z := by
  refine ⟨fun v => if h : c v ∈ L then z ⟨c v, h⟩ v else false, ?_⟩
  funext i v
  obtain ⟨yi, hyi⟩ := hz i
  simp only [readL, restr]
  by_cases hv : v ∈ interior G R c i
  · have hcv : c v = i := (mem_interior.1 hv).1
    have hL : c v ∈ L := hcv ▸ i.2
    have hi : (⟨c v, hL⟩ : {i // i ∈ L}) = i := Subtype.ext hcv
    simp only [hv, hL, hi, ite_true, dite_true]
  · simp only [hv, ite_false, ← hyi, restr]

/-- For one local dynamics the readings of the interiors are independent. -/
theorem pushLaw_readL_kernel (T : LocalDynamics G R) (x : Config V)
    (z : {i // i ∈ L} → Config V) :
    pushLaw (readL G R c L) (T.kernel x) z =
      ∏ i : {i // i ∈ L}, pushLaw (restr (interior G R c i)) (T.kernel x) (z i) := by
  by_cases hz : ∀ i : {i // i ∈ L}, ∃ y, restr (interior G R c i) y = z i
  · obtain ⟨y, rfl⟩ := exists_readL G R c L hz
    rw [pushLaw_readL, cylMass_kernel, outProb_biUnion, ← prod_coe_sort L]
    refine prod_congr rfl fun i _ => ?_
    rw [readL, pushLaw_restr, cylMass_kernel]
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have h0 : pushLaw (restr (interior G R c i)) (T.kernel x) (z i) = 0 := by
      unfold pushLaw
      exact sum_eq_zero fun y hy => absurd (mem_filter.1 hy).2 (hi y)
    rw [prod_eq_zero (mem_univ i) h0]
    unfold pushLaw
    refine sum_eq_zero fun y hy => ?_
    exact absurd (congrFun (mem_filter.1 hy).2 i) (hi y)

/-- The component laws of the interior readings at input `x`. -/
def compLawL {N : ℕ} (T : Fin N → LocalDynamics G R) (x : Config V) (s : Fin N)
    (i : {i // i ∈ L}) : Config V → ℝ :=
  pushLaw (restr (interior G R c i)) ((T s).kernel x)

theorem compLawL_isLaw {N : ℕ} (T : Fin N → LocalDynamics G R) (x : Config V) (s : Fin N)
    (i : {i // i ∈ L}) : IsLaw (compLawL G R c L T x s i) :=
  pushLaw_isLaw ⟨(T s).kernel_nonneg x, (T s).sum_kernel x⟩ _

variable {G R c L} {N : ℕ} {w : Fin N → ℝ} {T : Fin N → LocalDynamics G R}
  {P : Config V → Config V → ℝ}

/-- Given `x`, the readings of the interiors under a mixture of local dynamics form a mixture,
over the signal, of products over the blocks. -/
theorem pushLaw_readL_mix (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) :
    pushLaw (readL G R c L) (P x) = mixLaw w (compLawL G R c L T x) := by
  funext z
  have e : P x = fun y => ∑ s, w s * (T s).kernel x y := funext (hPdef x)
  rw [e, pushLaw_mix]
  simp only [mixLaw, prodLaw, compLawL, pushLaw_readL_kernel]

/-- The marginal of block `i` is the law of `Y_{I_i}` given `X = x`. -/
theorem pushLaw_restr_mixL (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) (i : {i // i ∈ L}) :
    pushLaw (restr (interior G R c i)) (P x) = margLaw w (compLawL G R c L T x) i := by
  funext z
  have e : P x = fun y => ∑ s, w s * (T s).kernel x y := funext (hPdef x)
  rw [e, pushLaw_mix]
  rfl

/-- `H(Y_{I_L} | X = x)` is the entropy of the law of the readings. -/
theorem entL_eq (x : Config V) :
    -∑ y, P x y * logb 2 (cylMass P x (L.biUnion (interior G R c)) y) =
      shannon (pushLaw (readL G R c L) (P x)) := by
  rw [shannon, sum_pushLaw_mul (readL G R c L) (P x)
    (fun z => logb 2 (pushLaw (readL G R c L) (P x) z))]
  simp only [pushLaw_readL]

/-- **Eq. (total) at a fixed input**, for the interiors with labels in `L`:
`H(Y_{I_L} | X = x) ≥ ∑_{i ∈ L} H(Y_{I_i} | X = x) - (#L - 1)_+ H(w)`. -/
theorem entL_ge (hw : IsLaw w) (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) :
    ∑ i ∈ L, -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) -
        ((#L - 1 : ℕ) : ℝ) * shannon w ≤
      -∑ y, P x y * logb 2 (cylMass P x (L.biUnion (interior G R c)) y) := by
  have hμ := compLawL_isLaw G R c L T x
  have h := klDiv_mixLaw_le_total hw hμ
  rw [klDiv_mixLaw_eq hw hμ] at h
  rw [entL_eq, pushLaw_readL_mix hPdef, ← sum_coe_sort L]
  simp only [blockEnt_eq, pushLaw_restr_mixL hPdef]
  rw [← Fintype.card_coe L]
  linarith

end Readings

/-! ## Eq. (total) for the retained interiors -/

section Kept

variable {G : SimpleGraph V} {R : ℕ} {c : V → V} {Srem : Finset V} {N : ℕ} {w : Fin N → ℝ}
  {T : Fin N → LocalDynamics G R} {P : Config V → Config V → ℝ} {ρ : Config V → ℝ}

/-- The empty blocks contribute nothing to `∑_j H(Y_{I_j} | X = x)`. -/
theorem sum_smallLabels_ent (hsum : ∀ x, ∑ y, P x y = 1) (x : Config V) :
    ∑ i ∈ smallLabels c Srem, -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) =
      ∑ i ∈ keptLabels c Srem, -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) := by
  rw [keptLabels, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · have he : interior G R c i = ∅ :=
      subset_empty.1 ((interior_subset_block i).trans (not_nonempty_iff_eq_empty.1 h).le)
    simp [he, cylMass_empty_eq hsum]

/-- **Eq. (total) at a fixed input** with `r` the number of nonempty removed blocks:
`H(Y_I | X = x) ≥ ∑_j H(Y_{I_j} | X = x) - (r-1)_+ H(w)`. -/
theorem keptEnt_ge_kept (hw : IsLaw w) (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) :
    ∑ i ∈ smallLabels c Srem, -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) -
        ((#(keptLabels c Srem) - 1 : ℕ) : ℝ) * shannon w ≤
      -∑ y, P x y * logb 2 (cylMass P x (keptInterior G R c Srem) y) := by
  rw [sum_smallLabels_ent (sum_mix_eq_one hw hPdef), keptInterior_eq]
  exact entL_ge hw hPdef x

/-- Eq. (total) averaged over the input, with `r = #(keptLabels c S)`. -/
theorem keptEnt_avg_ge_kept (hw : IsLaw w)
    (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (hρ : IsLaw ρ) :
    ∑ x, ρ x * ∑ i ∈ smallLabels c Srem,
        -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) -
        ((#(keptLabels c Srem) - 1 : ℕ) : ℝ) * shannon w ≤
      -∑ x, ∑ y, jointLaw P ρ x y * logb 2 (cylMass P x (keptInterior G R c Srem) y) := by
  rw [neg_sum_jointLaw (fun x y => logb 2 (cylMass P x (keptInterior G R c Srem) y)),
    ← sum_mul_sub_const hρ]
  exact sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (keptEnt_ge_kept hw hPdef x) (hρ.nonneg x)

/-- **Lemma 3, memory, for a mixture of local dynamics**, with `r` the number of nonempty removed
blocks: with coin panels, `I(X; Y) ≤ |M| (1 - h(η)) + (r - 1)_+ H(w)`. -/
theorem mutualInfo_le_kept [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (hrem : IsRemoval G a k c Srem) (hw : IsLaw w)
    (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (hρ : IsStationary P ρ)
    (hpos : ∀ x y, 0 < P x y) {η : ℝ} (hη : NoiseBound η P) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hcoin : localData k P ρ = localData k coinKernel uniformLaw) :
    mutualInfo P ρ ≤ #(missing G R c Srem) * (1 - binEntBits η) +
      ((#(keptLabels c Srem) - 1 : ℕ) : ℝ) * shannon w := by
  set I := keptInterior G R c Srem
  have hsum := sum_mix_eq_one hw hPdef
  have e : ∀ x, ∑ i ∈ smallLabels c Srem,
      -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) = #I := by
    intro x
    rw [card_keptInterior]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    simp only [cylMass_interior_coin hrem hw hPdef hρ hpos hcoin hi, logb_inv, logb_pow,
      logb_self_eq_one one_lt_two, mul_one, mul_neg, sum_neg_distrib, neg_neg, ← sum_mul,
      hsum, one_mul]
  have hA := keptEnt_avg_ge_kept (c := c) (Srem := Srem) hw hPdef hρ.isLaw
  simp only [e, ← sum_mul, hρ.isLaw.sum_eq_one, one_mul] at hA
  have hb := (condEntropy_bounds_gen hρ hpos hsum hη hη0 hη2 I).1
  have hY := outEntropy_le hρ
  have hcard : (#I : ℝ) + #Iᶜ = Fintype.card V := by exact_mod_cast card_add_card_compl I
  have hM : missing G R c Srem = Iᶜ := rfl
  rw [mutualInfo_eq hρ hpos, hM]
  linarith

/-- **Lemma 3, entropy rate, for mixtures of local dynamics**, with `r` the number of nonempty
removed blocks: two mixtures with noise floor `η ≤ 1/2` and the same panels at budget `k` have
`|H₁(Y | X) - H₂(Y | X)| ≤ |M| (1 - h(η)) + (r - 1)_+ max(H(w₁), H(w₂))`. -/
theorem condEntropy_gap_le_kept [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (hrem : IsRemoval G a k c Srem) {N₁ N₂ : ℕ} {w₁ : Fin N₁ → ℝ} {w₂ : Fin N₂ → ℝ}
    {T₁ : Fin N₁ → LocalDynamics G R} {T₂ : Fin N₂ → LocalDynamics G R}
    {P₁ P₂ : Config V → Config V → ℝ} {ρ₁ ρ₂ : Config V → ℝ} (hw₁ : IsLaw w₁) (hw₂ : IsLaw w₂)
    (hP₁ : ∀ x y, P₁ x y = ∑ s, w₁ s * (T₁ s).kernel x y)
    (hP₂ : ∀ x y, P₂ x y = ∑ s, w₂ s * (T₂ s).kernel x y)
    (hρ₁ : IsStationary P₁ ρ₁) (hρ₂ : IsStationary P₂ ρ₂) (hpos₁ : ∀ x y, 0 < P₁ x y)
    (hpos₂ : ∀ x y, 0 < P₂ x y) {η : ℝ} (hη₁ : NoiseBound η P₁) (hη₂ : NoiseBound η P₂)
    (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2) (heq : localData k P₁ ρ₁ = localData k P₂ ρ₂) :
    |condEntropy P₁ ρ₁ - condEntropy P₂ ρ₂| ≤ #(missing G R c Srem) * (1 - binEntBits η) +
      ((#(keptLabels c Srem) - 1 : ℕ) : ℝ) * max (shannon w₁) (shannon w₂) := by
  set I := keptInterior G R c Srem
  have e₁ := keptEntropy_localData_mix hrem hw₁ hP₁ hρ₁ hpos₁
  have e₂ := keptEntropy_localData_mix hrem hw₂ hP₂ hρ₂ hpos₂
  rw [heq, e₂] at e₁
  have a₁ := keptEnt_avg_ge_kept (c := c) (Srem := Srem) hw₁ hP₁ hρ₁.isLaw
  have a₂ := keptEnt_avg_ge_kept (c := c) (Srem := Srem) hw₂ hP₂ hρ₂.isLaw
  have u₁ := keptEnt_avg_le (c := c) (Srem := Srem) hw₁ hP₁ hρ₁.isLaw
  have u₂ := keptEnt_avg_le (c := c) (Srem := Srem) hw₂ hP₂ hρ₂.isLaw
  have b₁ := condEntropy_bounds_gen hρ₁ hpos₁ (sum_mix_eq_one hw₁ hP₁) hη₁ hη0 hη2 I
  have b₂ := condEntropy_bounds_gen hρ₂ hpos₂ (sum_mix_eq_one hw₂ hP₂) hη₂ hη0 hη2 I
  have hr : (0 : ℝ) ≤ ((#(keptLabels c Srem) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have m₁ := mul_le_mul_of_nonneg_left (le_max_left (shannon w₁) (shannon w₂)) hr
  have m₂ := mul_le_mul_of_nonneg_left (le_max_right (shannon w₁) (shannon w₂)) hr
  have hM : missing G R c Srem = Iᶜ := rfl
  rw [hM, abs_le]
  constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]

end Kept

/-! ## Lemma 3 for the shared model -/

section Shared

variable {G : SimpleGraph V} {R : ℕ} {c : V → V} {Srem : Finset V}
  {P : Config V → Config V → ℝ} {ρ : Config V → ℝ}

/-- **Lemma 3 for the shared model, memory.** Let the budget `B` force `H(S) ≤ b`. A system of
the shared model with `0 < p ≤ 1/2` and coin records at budget `k` has
`m_1 ≤ (C_1 |M| + (r - 1)_+ b) / n` for every removal partition with `r` nonempty removed blocks
and missing set `M`. -/
theorem memoryRate_le_kept [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (hrem : IsRemoval G a k c Srem) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {B : SignalBudget}
    {b : ℝ} (hBH : ∀ (N : ℕ) (w : Fin N → ℝ), IsLaw w → B N w → shannon w ≤ b)
    (h : IsSharedSystem G R p B P ρ) (hcoin : CoinRecords k P ρ) :
    memoryRate P ρ ≤ (capOne p * #(missing G R c Srem) +
      ((#(keptLabels c Srem) - 1 : ℕ) : ℝ) * b) / Fintype.card V := by
  have hpos := h.pos hp0 (by linarith)
  obtain ⟨N, w, T, hw, hB, hPdef, hη, hρ⟩ := exists_mix_of_shared h hp
  have hI := mutualInfo_le_kept hrem hw hPdef hρ hpos hη hp0.le hp hcoin.localData_eq
  have hr : (0 : ℝ) ≤ ((#(keptLabels c Srem) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb := mul_le_mul_of_nonneg_left (hBH N w hw hB) hr
  unfold memoryRate
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold capOne
  linarith

/-- **Lemma 3 for the shared model, entropy rate.** Let the budget `B` force `H(S) ≤ b`. Two
systems of the shared model with `0 < p ≤ 1/2` and the same panels at budget `k` have
`|h₁ - h₂| ≤ (C_1 |M| + (r - 1)_+ b) / n` for every removal partition with `r` nonempty removed
blocks. -/
theorem entropyRate_gap_le_kept [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (hrem : IsRemoval G a k c Srem) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {B : SignalBudget}
    {b : ℝ} (hBH : ∀ (N : ℕ) (w : Fin N → ℝ), IsLaw w → B N w → shannon w ≤ b)
    {P₁ P₂ : Config V → Config V → ℝ} {ρ₁ ρ₂ : Config V → ℝ}
    (h₁ : IsSharedSystem G R p B P₁ ρ₁) (h₂ : IsSharedSystem G R p B P₂ ρ₂)
    (heq : localData k P₁ ρ₁ = localData k P₂ ρ₂) :
    |entropyRate P₁ ρ₁ - entropyRate P₂ ρ₂| ≤ (capOne p * #(missing G R c Srem) +
      ((#(keptLabels c Srem) - 1 : ℕ) : ℝ) * b) / Fintype.card V := by
  have hpos₁ := h₁.pos hp0 (by linarith)
  have hpos₂ := h₂.pos hp0 (by linarith)
  obtain ⟨N₁, w₁, T₁, hw₁, hB₁, hP₁, hη₁, hρ₁⟩ := exists_mix_of_shared h₁ hp
  obtain ⟨N₂, w₂, T₂, hw₂, hB₂, hP₂, hη₂, hρ₂⟩ := exists_mix_of_shared h₂ hp
  have hg := condEntropy_gap_le_kept hrem hw₁ hw₂ hP₁ hP₂ hρ₁ hρ₂ hpos₁ hpos₂ hη₁ hη₂ hp0.le hp
    heq
  have hr : (0 : ℝ) ≤ ((#(keptLabels c Srem) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb := mul_le_mul_of_nonneg_left (max_le (hBH N₁ w₁ hw₁ hB₁) (hBH N₂ w₂ hw₂ hB₂)) hr
  unfold entropyRate
  rw [← sub_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold capOne
  linarith

end Shared

end Irrev.Share.Limit
