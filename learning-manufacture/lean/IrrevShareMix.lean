import IrrevShareMixTotal
import IrrevShareMixDom
import IrrevShareMixTail
import IrrevShareMixLemma3

/-! # Mixtures of products: the inequalities behind the sufficiency in Theorem 1

Entry module of the part of "When does shared randomness change what a graph can hide?"
(`shared.tex`) on mixtures of product laws (sections "Marginals and their missing dependence",
"Entropy and prediction bounds", "Two ways to use a large atom", "Predicting when the source has
a tiny tail" and "Paying for a wrong prediction").

Given the input `x`, the interior outputs of the removed blocks are independent given the common
signal `S`, so their law is a mixture over `S` of products over the blocks. The modules below
prove the inequalities that the paper applies to such mixtures, in pure finite probability:
a signal law `w` on a finite type, blocks `j : ι` (`r = |ι|`) with finite outcome types `Ω j`,
component laws `μ s j`, `P = mixLaw w μ = ∑_s w_s ⊗_j μ_{s,j}`, its marginals
`P_j = margLaw w μ j` and `Q = margProd w μ = ⊗_j P_j`. Information is in bits.

## Main results
* Eq. (total), `klDiv_mixLaw_le_total`: `KL(P ‖ Q) ≤ (r-1)_+ H(w)`; it is attained
  (`klDiv_diag`: two copies of one fair bit).
* Eq. (atom), `klDiv_mixLaw_le_atom`: for every atom `s₀` and block `i`, with `τ = 1 - w_{s₀}`,
  `KL(P ‖ Q) ≤ (r-1)_+ h(τ) + τ ∑_{j ≠ i} log |Ω_j|`; `klDiv_mixLaw_le_atom_max` with a most
  probable atom.
* Eq. (dom), `pow_mul_prodLaw_le_margProd` and `renyiDiv_prodLaw_le_dom`: `w_s^r P^s ≤ Q`,
  so `D_α(P^s ‖ Q) ≤ r h_s`.
* The bound on every draw, `renyiDiv_mixLaw_le_draw`: if every atom is at least `2^{-b}` then
  `D_α(P ‖ Q) ≤ (r-1)_+ b` for `0 < α ≤ ∞`; `renyiDiv_mixLaw_le_bitBudget` under the bit budget
  (with `⌊b⌋`).
* Eq. (below), `renyiDiv_mixLaw_le_below_component`, `renyiDiv_mixLaw_le_below`,
  `renyiDiv_mixLaw_le_below_max`: for `0 < α < 1`,
  `D_α(P ‖ Q) ≤ D_α(P^* ‖ Q) + α h_*/(1-α) ≤ (r + α/(1-α)) h_*`.
* Lemma 9, `lemma9_maxAtom`, `lemma9_tail`, `lemma9_tail_root`: `H_β(w) ≤ h` gives `h_* ≤ h` and
  `τ ≤ (ln 2) h`; for `0 < β < 1` and `(ln 2) h ≤ 2^{-1/(1-β)}`,
  `τ ≤ (4 (1-β) ln 2)^{1/β} h^{1/β}`.
* Paying for a wrong prediction, `renyiEnt_mixUnif_le`: for `ν = (1-w) U + w μ` and
  `1 < α ≤ ∞`, `H_α(ν) ≤ H_α(μ) + q_α log(1/w)`.
* One predictor for both parts, `renyiDivReal_mix_le_triangle`: for `P = (1-τ) P₁ + τ P₂`,
  `0 < τ ≤ 1`, `Q̃ = (Q + U)/2` and `1 < α ≤ ∞`,
  `D_α(P ‖ Q̃) ≤ 1 + q_α + max (D_α(P₁ ‖ Q), D_α(P₂ ‖ U) + q_α log τ)`.
* Lemma 3 in the shared model (`IrrevShareMixLemma3`), `memoryRate_le_shared` and
  `entropyRate_gap_le_shared`: for a removal partition with `r` removed blocks and missing set
  `M`, and a budget forcing `H(S) ≤ b`, `m_1 ≤ (C_1 |M| + (r-1)_+ b)/n` under coin records and
  `|h_1 - h_2| ≤ (C_1 |M| + (r-1)_+ b)/n` for identical panels.
-/

noncomputable section

namespace Irrev.Share.Mix

open Finset Real Irrev Irrev.Cap

/-- Two copies of one fair bit: given the signal `s`, both blocks output `s`. -/
def diagLaw : Bool → ∀ _ : Fin 2, Bool → ℝ := fun s _ b => if b = s then 1 else 0

/-- Eq. (total) is attained: for two blocks that copy a fair signal bit,
`KL(P ‖ Q) = 1 = (r - 1) H(w)`. -/
theorem klDiv_diag :
    klDiv (mixLaw (fun _ : Bool => (1 / 2 : ℝ)) diagLaw)
        (margProd (fun _ : Bool => (1 / 2 : ℝ)) diagLaw) =
      ((Fintype.card (Fin 2) - 1 : ℕ) : ℝ) * shannon (fun _ : Bool => (1 / 2 : ℝ)) := by
  have hH : shannon (fun _ : Bool => (1 / 2 : ℝ)) = 1 := by simp [shannon]
  rw [hH, klDiv, ← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp [mixLaw, margProd, prodLaw, margLaw, diagLaw, Fin.prod_univ_two]
  norm_num

end Irrev.Share.Mix
