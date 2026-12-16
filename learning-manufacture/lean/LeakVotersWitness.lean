import LeakVotersBasic
import LeakReduceExtract
import LeakReduceBudget

/-! # From random tapes to witness counts (voters.tex, §9)

There are `M` components `D_i(x, w)` on `m` private bits and `L` linear seed maps `E_j` from
`S` (the `R`-bit strings) to `m` bits. Group `(i, j)` votes `D_i(x, E_j(v) ⊕ z)` on the seed
`((v, z), mask)`, where `z` is the shared offset and the `p` mask bits are ignored. The maps are
used only through the interface `ExtractorProperty` of the preceding paper's formalization
(flat sources of `2^H` seeds, error `1/12`).

Main results
* `mix_offset`: for each `z`, the offset `w ↦ w ⊕ z` does not change the mixture probability.
* `few_witness_v` ("Fix `z`"): if `P(y) ≥ 4/5`, fewer than `2^H` strings `v` have a position at
  which at most `3/5` of the votes agree with `y`.
* `witness_card`: hence fewer than `2^{H+m+p}` seeds witness `y`.
* `mix_lt_of_valid`: if `H + m + p ≤ ⌊√r⌋`, every valid answer has `P(y) < 4/5`.
* `amp_budget`: with `H = ⌊⌊√R⌋/2⌋` and `(2(m + p) + 2)² ≤ R`, `H + m + p ≤ ⌊√(R + m + p)⌋`.
* `majority_predicts`: if `y` is not a valid answer, the majority of the votes at every `x`
  equals `y_x` except on fewer than `2^{⌊√r⌋}` of the `2^r` seeds.
-/

namespace Leak.Voters
open Finset Leak.Reduce
open scoped BigOperators

noncomputable section

variable {ι : Type*} {m : ℕ}

/-- The offset `w ⊕ z`. -/
def offset (w z : Fin m → Bool) : Fin m → Bool := fun k => xor (w k) (z k)

theorem offset_offset (w z : Fin m → Bool) : offset (offset w z) z = w := by
  funext k; simp [offset]

/-- **The offset preserves the mixture.** -/
theorem mix_offset {M : ℕ} (D : Fin M → ι → (Fin m → Bool) → Bool) (z : Fin m → Bool)
    (y : ι → Bool) : 𝔼 i, pr (fun w => word (D i) (offset w z) = y) = mix D y := by
  unfold mix
  rw [pr, expect_prod]
  refine Finset.expect_congr rfl fun i _ => ?_
  unfold pr
  exact Fintype.expect_equiv ⟨fun w => offset w z, fun w => offset w z,
    fun w => offset_offset w z, fun w => offset_offset w z⟩ _ _ (fun _ => rfl)

variable {S : Type*} [Fintype S] {M L H : ℕ}

/-- The fraction of groups `(i, j)` whose vote at `x` on `(v, z)` agrees with `c`. -/
def pairSupport (Ext : Fin L → S → (Fin m → Bool)) (D : Fin M → ι → (Fin m → Bool) → Bool)
    (v : S) (z : Fin m → Bool) (x : ι) (c : Bool) : ℝ :=
  𝔼 g : Fin M × Fin L, ind (D g.1 x (offset (Ext g.2 v) z) = c)

open Classical in
/-- **Fix `z`** (§9). If `P(y) ≥ 4/5`, fewer than `2^H` strings `v` witness `y`. -/
theorem few_witness_v (hM : 0 < M) (Ext : Fin L → S → (Fin m → Bool))
    (D : Fin M → ι → (Fin m → Bool) → Bool) (hExt : ExtractorProperty Ext H (1 / 12))
    (z : Fin m → Bool) {y : ι → Bool} (hy : 4 / 5 ≤ mix D y) :
    (univ.filter fun v => ∃ x, pairSupport Ext D v z x (y x) ≤ 3 / 5).card < 2 ^ H := by
  by_contra hc
  push Not at hc
  set A := univ.filter fun v => ∃ x, pairSupport Ext D v z x (y x) ≤ 3 / 5 with hAdef
  have hA : A.Nonempty := by
    rw [← Finset.card_pos]; exact lt_of_lt_of_le (pow_pos (by norm_num) H) hc
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  -- the test of component `i`
  have hext : ∀ i, pr (fun w => word (D i) (offset w z) = y) - 1 / 12 ≤
      𝔼 v ∈ A, 𝔼 j, ind (word (D i) (offset (Ext j v) z) = y) := fun i => by
    have := hExt A hc (fun w => word (D i) (offset w z) = y)
    linarith [(abs_le.mp this).1]
  have hlow : mix D y - 1 / 12 ≤
      𝔼 i, 𝔼 v ∈ A, 𝔼 j, ind (word (D i) (offset (Ext j v) z) = y) := by
    have h := Finset.expect_le_expect (s := univ) (fun i _ => hext i)
    rw [Finset.expect_sub_distrib, Fintype.expect_const] at h
    rw [← mix_offset D z y]
    exact h
  have hup : 𝔼 i, 𝔼 v ∈ A, 𝔼 j, ind (word (D i) (offset (Ext j v) z) = y) ≤ 3 / 5 := by
    rw [Finset.expect_comm]
    refine (Finset.expect_le_expect (g := fun _ => (3 / 5 : ℝ)) fun v hv => ?_).trans
      (by rw [Finset.expect_const hA])
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hv).2
    refine le_trans ?_ hx
    unfold pairSupport
    rw [expect_prod]
    exact Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ =>
      ind_mono fun h => by rw [← h]; rfl
  linarith

/-- The amplified votes: group `g ≅ (i, j)` votes `D_i(x, E_j(v) ⊕ z)` on `((v, z), mask)`. -/
def ampVote (Ext : Fin L → S → (Fin m → Bool)) (D : Fin M → ι → (Fin m → Bool) → Bool)
    (p : ℕ) : Fin (M * L) → ι → (S × (Fin m → Bool)) × (Fin p → Bool) → Bool :=
  fun g x u => D (finProdFinEquiv.symm g).1 x (offset (Ext (finProdFinEquiv.symm g).2 u.1.1) u.1.2)

omit [Fintype S] in
theorem agree_ampVote (Ext : Fin L → S → (Fin m → Bool))
    (D : Fin M → ι → (Fin m → Bool) → Bool) (p : ℕ) (x : ι)
    (u : (S × (Fin m → Bool)) × (Fin p → Bool)) (c : Bool) :
    agreeVotes (ampVote Ext D p) x u c = pairSupport Ext D u.1.1 u.1.2 x c := by
  unfold agreeVotes pairSupport ampVote
  exact Fintype.expect_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)

open Classical in
/-- **The witness count**: fewer than `2^{H+m+p}` seeds witness a word with `P(y) ≥ 4/5`. -/
theorem witness_card (hM : 0 < M) (Ext : Fin L → S → (Fin m → Bool))
    (D : Fin M → ι → (Fin m → Bool) → Bool) (hExt : ExtractorProperty Ext H (1 / 12)) (p : ℕ)
    {y : ι → Bool} (hy : 4 / 5 ≤ mix D y) :
    (univ.filter fun u => Witness (ampVote Ext D p) y u).card < 2 ^ (H + m + p) := by
  let bad : S × (Fin m → Bool) → Prop := fun vz => ∃ x, pairSupport Ext D vz.1 vz.2 x (y x) ≤ 3 / 5
  have hw : (univ.filter fun u => Witness (ampVote Ext D p) y u) =
      univ.filter fun u : (S × (Fin m → Bool)) × (Fin p → Bool) => bad u.1 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Witness, agree_ampVote, bad]
  rw [hw, masked_bad_card bad p]
  have hz : (univ.filter bad).card < 2 ^ H * 2 ^ m := by
    have hsplit : (univ.filter bad).card =
        ∑ z : Fin m → Bool, (univ.filter fun v => ∃ x, pairSupport Ext D v z x (y x) ≤ 3 / 5).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_filter]
    rw [hsplit]
    calc ∑ z : Fin m → Bool, (univ.filter fun v => ∃ x,
          pairSupport Ext D v z x (y x) ≤ 3 / 5).card
        < ∑ _z : Fin m → Bool, 2 ^ H :=
          Finset.sum_lt_sum_of_nonempty univ_nonempty fun z _ =>
            few_witness_v hM Ext D hExt z hy
      _ = 2 ^ H * 2 ^ m := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            smul_eq_mul, mul_comm]
  rw [pow_add, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hz (by positivity)

/-- **Every valid answer has `P(y) < 4/5`** (§9) when `H + m + p ≤ ⌊√r⌋`. -/
theorem mix_lt_of_valid (hM : 0 < M) (Ext : Fin L → S → (Fin m → Bool))
    (D : Fin M → ι → (Fin m → Bool) → Bool) (hExt : ExtractorProperty Ext H (1 / 12))
    {p r : ℕ} (hHp : H + m + p ≤ Nat.sqrt r) {y : ι → Bool}
    (hy : Valid (ampVote Ext D p) r y) : mix D y < 4 / 5 := by
  classical
  by_contra hc
  push Not at hc
  have h1 := witness_card hM Ext D hExt p hc
  have h2 : 2 ^ (H + m + p) ≤ 2 ^ Nat.sqrt r := Nat.pow_le_pow_right (by norm_num) hHp
  unfold Valid at hy
  have : (univ.filter fun u => Witness (ampVote Ext D p) y u).card <
      (univ.filter fun u => Witness (ampVote Ext D p) y u).card := by
    calc _ < 2 ^ (H + m + p) := h1
      _ ≤ 2 ^ Nat.sqrt r := h2
      _ ≤ _ := by convert hy
  exact lt_irrefl _ this

/-- **The budget** (§9): `H = ⌊⌊√R⌋/2⌋` and `(2(m + p) + 2)² ≤ R` give `H + m + p ≤ ⌊√r⌋` for
`r = R + m + p`. -/
theorem amp_budget {R p : ℕ} (h : (2 * (m + p) + 2) ^ 2 ≤ R) :
    Nat.sqrt R / 2 + m + p ≤ Nat.sqrt (R + m + p) := by
  have := threshold_budget h
  rw [add_assoc, add_assoc]
  omega

/-- **The majority predicts a word that is not valid** (§9, "Equivalence"). If `y` is not a
valid answer, at every position the majority of the votes equals `y_x` on all but fewer than
`2^{⌊√r⌋}` of the `2^r` seeds. -/
theorem majority_predicts {U : Type*} [Fintype U] {L' r : ℕ} (hU : Fintype.card U = 2 ^ r)
    (V : Fin L' → ι → U → Bool) {y : ι → Bool} (hy : ¬ Valid V r y) (x : ι) :
    1 - (2 : ℝ) ^ Nat.sqrt r / 2 ^ r < pr (fun u => 1 / 2 < agreeVotes V x u (y x)) := by
  classical
  unfold Valid at hy
  push Not at hy
  have hsub : ∀ u, ¬ Witness V y u → 1 / 2 < agreeVotes V x u (y x) := by
    intro u hu
    unfold Witness at hu
    push Not at hu
    linarith [hu x]
  have : Nonempty U := by
    rw [← Fintype.card_pos_iff, hU]; positivity
  have hle : pr (fun u => ¬ Witness V y u) ≤ pr (fun u => 1 / 2 < agreeVotes V x u (y x)) :=
    pr_mono fun u hu => hsub u hu
  rw [pr_not, pr_eq_card, hU] at hle
  have hcard : ((univ.filter fun u => Witness V y u).card : ℝ) < 2 ^ Nat.sqrt r := by
    exact_mod_cast hy
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  have : ((univ.filter fun u => Witness V y u).card : ℝ) / ((2 ^ r : ℕ) : ℝ) <
      (2 : ℝ) ^ Nat.sqrt r / 2 ^ r := by
    push_cast
    exact div_lt_div_of_pos_right hcard hpos
  linarith

end

end Leak.Voters
