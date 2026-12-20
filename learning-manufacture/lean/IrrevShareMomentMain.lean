import IrrevShareMomentLimit
import IrrevShareMomentExample

/-!
# Prediction with a small signal alphabet: main statements

"When does shared randomness change what a graph can hide?", sections "Prediction with a small
signal alphabet" (Proposition 13, "Why small groups determine the joint law", "Prediction") and
"Two signal values can require three sites". Entry module of the part; the statements are proved
in the modules below.

* `IrrevShareMomentLemma`, the moment argument after Chen and Moitra:
  - `momentGap c v A` is `Δ(A) = ∑_s c_s ∏_{j ∈ A} v_{js}`; `momentGap_eq_zero`: if `Δ` vanishes
    on all groups of fewer than `d` tests, it vanishes on all groups (`momentGap_eq_zero_of_support`
    with `d` the number of nonzero weights);
  - `mixture_tests_eq`: two mixtures with at most `m` components agreeing on all groups of at most
    `2m - 1` tests agree on all groups;
  - `mixLaw_eq_of_marg`, `mixLaw_fin_eq_of_marg`: two mixtures of at most `m` product laws whose
    marginals on all sets of at most `2m - 1` blocks coincide are equal.
* `IrrevShareMomentExample`, sharpness:
  - `marg_lawMu_eq_lawNu`, `lawNu_sub_lawMu_one`, `lawMu_ne_lawNu`, `three_sites_needed`: the bias
    laws `μ = ¼δ_0 + ¾δ_{2/3}` and `ν = ¾δ_{1/3} + ¼δ_1` give laws on three sites with the same
    marginals on at most two sites and `Pr_ν(111) - Pr_μ(111) = (1 - 2p)^3/18`;
  - `two_site_panels_not_enough`: the same as two shared systems with two signal values and
    identical panels at width `2`, with different transition laws.
* `IrrevShareMomentPredict`, Proposition 13 on one graph:
  - `cylMass_keptInterior_eq`: with blocks of at most `K` sites and `(2m - 1) K ≤ k`, the panels at
    width `k` of a shared system with at most `m` signal values determine the joint law
    `P_{x,I}` of all retained interior outputs;
  - `keptPred_renyiDiv_le`: `D_α(P_x ‖ P_{x,I} ⊗ U_M) ≤ C_α |M|` for every order;
  - `predSh_le_support`: `P_{α,R,k}(G) ≤ C_α (s_{a,K}(G) + 2 (D+1)^R a)`, `K = ⌊k/(2m-1)⌋`.
* `IrrevShareMomentLimit`, Proposition 13 itself:
  - `proposition13`: for budgets `1 ≤ m(k) = o(k)`, `sup_R limsup_k sup_G P_{α,R,k}(G) = C_α θ`
    (and the same with `liminf`) for every order `0 < α ≤ ∞`.

This module adds the one-graph sandwich `proposition13_graph` (ignoring the signal below, the
predictor of Proposition 13 above) and the non-vacuity statement `proposition13_const` (any fixed
number of signal values satisfies the hypothesis `m(k) = o(k)`).
-/

noncomputable section

namespace Irrev.Share.Moment

open Filter Asymptotics Irrev Irrev.Cap
open scoped ENNReal

/-- **Proposition 13 on one graph.** For `m ≥ 1` signal values, `k ≥ 2m - 1` and
`K = ⌊k/(2m-1)⌋`, the risk with a signal lies between the risk of model (1) (ignore the signal)
and the bound of the predictor `P_{x,I} ⊗ U_M`:
`P^{(1)}_{α,R,k}(G) ≤ P_{α,R,k}(G) ≤ C_α (s_{a,K}(G) + 2 (D+1)^R a)`. -/
theorem proposition13_graph {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D R m k : ℕ} {p a : ℝ} (hD : MaxDegreeLE G D)
    (hm : 1 ≤ m) (hk : 2 * m - 1 ≤ k) (ha : 0 ≤ a) {α : ℝ≥0∞} (hα : α ≠ 0) (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    predRK G p R k α ≤ predSh G p (supportBudget m) R k α ∧
      predSh G p (supportBudget m) R k α ≤
        capAlpha α p * (sAK G a (k / (2 * m - 1)) + 2 * ((D : ℝ) + 1) ^ R * a) :=
  ⟨predRK_le_predSh hm hα, predSh_le_support hD hm hk ha hα hp0 hp⟩

/-- A fixed number of signal values is `o(k)`. -/
theorem isLittleO_const_natCast (c : ℝ) : (fun _ : ℕ => c) =o[atTop] fun k => (k : ℝ) :=
  (isLittleO_const_id_atTop c).comp_tendsto tendsto_natCast_atTop_atTop

/-- **Proposition 13 with a fixed alphabet** (the hypotheses of `proposition13` are satisfiable):
with at most `m₀ ≥ 1` signal values at every width,
`sup_R limsup_k sup_G P_{α,R,k}(G) = C_α θ(𝒢)`. -/
theorem proposition13_const {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)}
    [∀ i, DecidableRel (G i).Adj] {D : ℕ} {p : ℝ} (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        predSh (G i) p (supportBudget m₀) R k α) atTop) (capAlpha α p * theta G) :=
  (proposition13 hD hp0 hp hα (m := fun _ => m₀) (fun _ => hm₀)
    (isLittleO_const_natCast _)).1

end Irrev.Share.Moment
