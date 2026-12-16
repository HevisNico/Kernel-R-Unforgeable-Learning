import LeakReduceLocal
import LeakReduceSlices
import LeakReduceExtract
import LeakReduceConsensus

/-! # Assembling the converse direction of Theorem 3 (consensus.tex, §§15–22)

The three steps of §15 are chained as finite statements.

* `low_prob_of_valid` (§§19, 21): every valid answer of the consensus instance built from the
  amplified sampler has probability at most `0.80` under the sampler, when the voters realize
  the votes `U(Ext_i v)` exactly for every mask (`compile_xor`), the maps satisfy the extractor
  interface and `H + p ≤ ⌊√r⌋`.
* `mass_drop_of_low_prob` (§18): hence, while the mass is at least `δ`, every answer of
  probability at most `0.80` cuts it below `0.99` of its value (contrapositive of
  `cheap_extension`).
* `not_recovered` (§18): once the mass is below `δ`, the decoder table does not equal the
  interpolation of the chosen message with probability `δ`.
* `separation_of_no_recovery` (§16): if at no step the decoder recovers the message with
  probability `δ = η/(2q)`, no step is dangerous and enumerating the `q^{k+1}` seeds separates
  acceptance probabilities `≥ 2/3` and `≤ 1/3`.
-/

namespace Leak.Reduce
open Finset
open scoped BigOperators

noncomputable section

/-! ### Valid answers have small probability -/

/-- **Every valid answer has probability at most `0.80`** (§19 "Why this suffices" with the
masks of §21). The seeds of the consensus instance are pairs `(v, mask)`; the voters return the
votes `U(Ext_i v)` exactly, whatever the mask. -/
theorem low_prob_of_valid {S ι : Type*} [Fintype S] {L m' H p r : ℕ}
    (Ext : Fin L → S → (Fin m' → Bool)) (U : (Fin m' → Bool) → ι → Bool)
    (hExt : ExtractorProperty Ext H (1 / 12)) (hHp : H + p ≤ Nat.sqrt r)
    (V : Fin L → ι → S × (Fin p → Bool) → Bool)
    (hV : ∀ i x v mask, V i x (v, mask) = U (Ext i v) x) (y : ι → Bool) (hy : Valid V r y) :
    pr (fun u => U u = y) ≤ 0.80 := by
  classical
  by_contra hc
  push Not at hc
  have hfew := few_bad_seeds Ext U y hExt hc
  have hw : (univ.filter fun u : S × (Fin p → Bool) => Witness V y u) =
      univ.filter fun u : S × (Fin p → Bool) => ∃ x, support Ext U y u.1 x ≤ 3 / 5 := by
    ext ⟨v, mask⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Witness, agreeVotes, support, hV]
  unfold Valid at hy
  rw [hw, masked_bad_card (fun v => ∃ x, support Ext U y v x ≤ 3 / 5) p] at hy
  have : (univ.filter fun v => ∃ x, support Ext U y v x ≤ 3 / 5).card * 2 ^ p < 2 ^ H * 2 ^ p :=
    Nat.mul_lt_mul_of_pos_right hfew (by positivity)
  rw [← pow_add] at this
  have h2 : 2 ^ (H + p) ≤ 2 ^ Nat.sqrt r := Nat.pow_le_pow_right (by norm_num) hHp
  omega

/-! ### The mass drops at every valid answer -/

/-- **Every valid answer forces the drop** (§18). If the sampled word `U` equals the answer `y`
with probability at most `0.80` (for instance by `low_prob_of_valid`), and the mass is at least
`δ`, then the block `y` cuts the mass below `0.99` of its value. -/
theorem mass_drop_of_low_prob {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k' : ℕ}
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {a J n m d e : ℕ}
    (W : Ω → K → (Fin k' → K) → K) (js : Fin a → K) (Ps : Fin a → (Fin k' → K) → K)
    (jn : K) (Py : (Fin k' → K) → K) (grid : Finset (Fin k' → K)) (y : (Fin k' → K) → Bool)
    (hgrid : 1 ≤ grid.card) (hy : ∀ g ∈ grid, Py g = bitK (y g)) (hPy : LineDeg Py d)
    (hq : d + 2 * e + 1 < Fintype.card K) (he : Fintype.card K - 1 ≤ 4 * (e + 1))
    (hn : n = 16 * m) (hm : 16 * grid.card ≤ 2 ^ m) {δ : ℝ} (hδ : 0 < δ)
    (hJ : 4 ≤ δ * J) (hμ : δ ≤ mass W js Ps)
    (hlow : pr (fun t : (Fin J → Ω × (Fin a → Fin k' → K)) × (Fin n → Fin k' → K) =>
      ∀ g ∈ grid, sampleWord W js Ps jn d e t.1 t.2 g = y g) ≤ 0.80) :
    mass W (Fin.snoc js jn) (Fin.snoc Ps Py) < 0.99 * mass W js Ps := by
  by_contra hc
  push Not at hc
  have := cheap_extension W js Ps jn Py grid y hgrid hy hPy hq he hn hm hδ hJ hμ hc
  linarith

/-! ### No recovery after the last block -/

/-- The table on `K × K^{k'}` read as a function of the first coordinate. -/
def curryT {K : Type*} {k' : ℕ} (W : (Fin (k' + 1) → K) → K) : K → (Fin k' → K) → K :=
  fun j z => W (Fin.cons j z)

/-- **No recovery once the mass is small** (§18). If the slices are those of the
interpolation `Pf` of the chosen message and the mass is below `δ`, the decoder equals `Pf`
everywhere with probability below `δ`. -/
theorem not_recovered {K : Type*} [Field K] [Fintype K] {k' : ℕ} {Ω : Type*} [Fintype Ω]
    {a : ℕ} (W : Ω → (Fin (k' + 1) → K) → K) (js : Fin a → K)
    (Ps : Fin a → (Fin k' → K) → K) (Pf : (Fin (k' + 1) → K) → K)
    (hPs : ∀ t z, Ps t z = Pf (Fin.cons (js t) z)) {δ : ℝ}
    (hμ : mass (fun ω => curryT (W ω)) js Ps < δ) : pr (fun ω => W ω = Pf) < δ := by
  refine lt_of_le_of_lt (pr_mono fun ω h => ?_) (recover_lt (fun ω => curryT (W ω)) js Ps
    (curryT Pf) (fun t z => hPs t z) hμ)
  simp only [h]

/-! ### Separation -/

/-- **No dangerous step** (§16). If at every step `j` the decoder built from the weights of the
step (which do not depend on the message of the step) recovers the interpolation `P j` of the
message with probability below `δ = η/(2q)`, then no step is dangerous, and with
`η = 1/(32 s)`, `m ≤ s`, enumerating the seeds `(z, b')` separates acceptance probabilities at
least `2/3` from those at most `1/3`. -/
theorem separation_of_no_recovery {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}
    (ψ : Pairing K) {m d n m' s : ℕ} (C : (Fin m → Bool) → Bool)
    (h : Fin m → (Fin k → K) × K → Bool) (P : Fin m → (Fin k → K) → K)
    (hP : ∀ j, LineDeg (P j) d) (hcode : ∀ j, h j = codeBit ψ (P j)) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hs : 2 ≤ s) (hms : m ≤ s)
    (hq : 1024 * (d + 1) / (1 / (32 * s : ℝ)) ^ 4 ≤ (Fintype.card K : ℝ))
    (hn : n = 16 * m') (hm : 16 * Fintype.card (Fin k → K) ≤ 2 ^ m')
    (hrec : ∀ j, pr (fun t : (Fin m → Bool) × (((Fin k → K) × K) × (Fin n → Fin k → K)) =>
      ∀ x, localDec ψ (fun z b => wdiff C h j (z, b) t.1) (1 / (32 * s : ℝ)) d t.2.1.1 t.2.1.2
        t.2.2 x = P j x) < (1 / (32 * s : ℝ)) / (2 * Fintype.card K)) :
    (2 / 3 ≤ 𝔼 r, bv (C r) → 1 / 2 < 𝔼 ω, bv (C (fun j => h j ω))) ∧
      (𝔼 r, bv (C r) ≤ 1 / 3 → 𝔼 ω, bv (C (fun j => h j ω)) < 1 / 2) := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hη0 : (0 : ℝ) < 1 / (32 * s) := by positivity
  have hη : (1 : ℝ) / (32 * s) ≤ 1 / 64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine separation C h (by omega) hms fun j => ?_
  by_contra hc
  push Not at hc
  have := one_bit_recovery ψ C h j (hP j) (hcode j) hk hd hη0 hη hq hn hm hc
  linarith [hrec j]

end

end Leak.Reduce
