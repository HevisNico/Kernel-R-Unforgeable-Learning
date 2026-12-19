import IrrevReplSimOneShot
import IrrevCapUpperPredict
import IrrevBridgeLocalNoise

/-!
# Simulation of a private device on one graph

The simulation direction of Theorem 1 of the note "What does the graph decide? A replacement
theorem for hidden communication on graphs" for the panels row, on one graph (pages 4-5), in the
exact privacy condition of the repository, `Local.Private k P`: the output on any `≤ k` sites is
uniform given every input.

The note bounds `D(P_x ‖ Q)` for a proposal `Q = ⊗_F π_{I_F} ⊗ Unif` (eq. (5)) and passes to a
uniform tail by bounded differences. Here the tail is obtained from the Rényi bound of the
repository instead (a Chernoff bound, `excess_le_rpow`), and the proposal is explicit:

* `cylMass_keptInterior_of_private`: under privacy the output on the interiors `I` of the removed
  parts is exactly uniform given every input (the parts have at most `k` sites and their interiors
  are conditionally independent, `outProb_biUnion`).
* `predictor_eq_uniform`: hence the panel predictor of the repository (`predictor`) is the uniform
  law `2^{-n}`, independently of the input and of the system: both parties know the proposal.
* `div_uniform_le`: `D(P_x ‖ Unif) ≤ C_1 θ' n` and `D_α(P_x ‖ Unif) ≤ C_α θ' n` for every input,
  `α > 0`, `α ≠ 1`, with `θ' = s_{a,k}(G) + 2 (D+1)^R a`.
* `simulation_graph`: rejection sampling from the uniform law with `N = ⌈2^L n⌉` candidates
  (`M = N + 1` messages) simulates the device with
  `TV(out x, P_x) ≤ 2 · 2^{(α - 1)(n C_α θ' - L)} + e^{-n/2}` for every input `x`, `α > 1`.
* `logb_ceil_add_one_le`: `log₂ M ≤ L + log₂ n + 2` for `L ≥ 0`, `n ≥ 1`.
-/

noncomputable section

namespace Irrev.Repl.Sim

open Finset Irrev Irrev.Positive Irrev.Cap.Upper

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ}

/-- **Privacy makes the kept interiors uniform.** For a removal partition at width `k`, the output
on `I = ⋃_F I_F` is uniform given every input. -/
theorem cylMass_keptInterior_of_private [DecidableRel G.Adj] {a : ℝ} {k : ℕ} {c : V → V}
    {Srem : Finset V} (hrem : IsRemoval G a k c Srem) {p : ℝ} {P : Config V → Config V → ℝ}
    {π : Config V → ℝ} (hsys : IsFlipSystem G R p P π) (hpriv : Bridge.Local.Private k P)
    (x y : Config V) :
    cylMass P x (keptInterior G R c Srem) y = (2 ^ #(keptInterior G R c Srem))⁻¹ := by
  obtain ⟨S, hp0, hp1, rfl, -⟩ := hsys
  rw [cylMass_kernel, outProb_keptInterior]
  have hi : ∀ i ∈ smallLabels c Srem, outProb (flipDyn S p hp0 hp1) x (interior G R c i) y =
      (2 ^ #(interior G R c i))⁻¹ := by
    intro i hi
    rw [← cylMass_kernel]
    exact hpriv x _ ((card_le_card (interior_subset_block i)).trans (card_block_small hrem hi)) y
  rw [prod_congr rfl hi, prod_inv_distrib, prod_pow_eq_pow_sum]
  congr 2
  unfold keptInterior
  rw [card_biUnion]
  intro i _ j _ hij
  refine disjoint_left.2 fun v hvi hvj => hij ?_
  rw [← (mem_interior.1 hvi).1, ← (mem_interior.1 hvj).1]

/-- **Under privacy the panel predictor is the uniform law**, whatever the input. -/
theorem predictor_eq_uniform [DecidableRel G.Adj] {a : ℝ} {k : ℕ} {c : V → V}
    {Srem : Finset V} (hrem : IsRemoval G a k c Srem) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hsys : IsFlipSystem G R p P π)
    (hpriv : Bridge.Local.Private k P) (x y : Config V) :
    predictor G R c Srem (localData k P π) x y = uniformLaw y := by
  obtain ⟨T, hT, hπ, hP, -⟩ := hsys.spec hp0 hp
  subst hT
  unfold predictor
  rw [keptLik_localData T c hrem hπ hP, cylMass_keptInterior_of_private hrem hsys hpriv]
  unfold uniformLaw missing
  rw [← mul_inv, ← pow_add, card_compl_add_card]

/-- A system of model (1) has stochastic rows. -/
theorem isLaw_row_of_flipSystem {p : ℝ} {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (hsys : IsFlipSystem G R p P π) (x : Config V) : IsLaw (P x) := by
  obtain ⟨S, hp0, hp1, rfl, -⟩ := hsys
  exact ⟨(flipDyn S p hp0 hp1).kernel_nonneg x, (flipDyn S p hp0 hp1).sum_kernel x⟩

theorem isLaw_uniformLaw : IsLaw (uniformLaw (V := V)) := isStationary_coin.isLaw

omit [DecidableEq V] in
theorem uniformLaw_pos (y : Config V) : 0 < uniformLaw y := by
  unfold uniformLaw
  positivity

/-- **The uniform proposal is close to every row.** Under privacy, for every input `x`,
`D(P_x ‖ Unif) ≤ C_1 θ' n` and `D_α(P_x ‖ Unif) ≤ C_α θ' n` for `α > 0`, `α ≠ 1`, with
`θ' = s_{a,k}(G) + 2 (D+1)^R a` (divergences in bits). -/
theorem div_uniform_le [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) {k : ℕ} (hk : 1 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {P : Config V → Config V → ℝ}
    {π : Config V → ℝ} (hsys : IsFlipSystem G R p P π) (hpriv : Bridge.Local.Private k P) :
    (∀ x, klDiv (P x) uniformLaw ≤
      capOne p * (sFrac G a k + 2 * (D + 1) ^ R * a) * Fintype.card V) ∧
    (∀ α : ℝ, 0 < α → α ≠ 1 → ∀ x, renyiDiv α (P x) uniformLaw ≤
      capRenyi α p * (sFrac G a k + 2 * (D + 1) ^ R * a) * Fintype.card V) := by
  obtain ⟨c, Srem, hrem⟩ := exists_removal (G := G) a hk
  obtain ⟨-, -, h3, -, h5⟩ := predictor_spec (R := R) hrem hp0 hp hsys
  have hU : ∀ x, predictor G R c Srem (localData k P π) x = uniformLaw := fun x =>
    funext (predictor_eq_uniform hrem hp0 hp hsys hpriv x)
  have hm := card_missing_le (R := R) hD ha hrem
  refine ⟨fun x => ?_, fun α hα0 hα1 x => ?_⟩
  · have h := h3 x
    rw [hU] at h
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hm (capOne_nonneg p))
  · have h := h5 α hα0 hα1 x
    rw [hU] at h
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hm (capRenyi_nonneg hα0 hα1 hp0 hp))

/-- **Simulation on one graph.** Under privacy at width `k ≥ 1`, rejection sampling from the
uniform law with `N = ⌈2^L n⌉` public candidates (`M = N + 1` messages; the public randomness and
the decoder depend only on `n` and `L`) simulates the device with
`TV(out x, P_x) ≤ 2 · 2^{(α - 1)(n C_α θ' - L)} + e^{-n/2}` for every input `x` and `α > 1`,
`θ' = s_{a,k}(G) + 2 (D+1)^R a`. -/
theorem simulation_graph [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) {k : ℕ}
    (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hsys : IsFlipSystem G R p P π)
    (hpriv : Bridge.Local.Private k P) {α : ℝ} (hα : 1 < α) (L : ℝ) :
    ∃ S : OneWay (Config V) (Config V), S.M = ⌈(2 : ℝ) ^ L * Fintype.card V⌉₊ + 1 ∧
      ∀ x, tv (S.out x) (P x) ≤ 2 * 2 ^ ((α - 1) * (Fintype.card V * capRenyi α p *
        (sFrac G a k + 2 * (D + 1) ^ R * a) - L)) + Real.exp (-(Fintype.card V / 2)) := by
  have hlaw := isLaw_row_of_flipSystem hsys
  refine ⟨rejection P hlaw uniformLaw isLaw_uniformLaw L ⌈(2 : ℝ) ^ L * Fintype.card V⌉₊, rfl,
    fun x => ?_⟩
  refine (tv_rejection_le_of_le (Nat.cast_nonneg _) (Nat.le_ceil _) x).trans ?_
  gcongr
  refine (excess_le_rpow (hlaw x) uniformLaw_pos hα L).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h := (div_uniform_le (R := R) hD hk ha hp0 hp hsys hpriv).2 α (by linarith)
    (by linarith) x
  have hα1 : 0 ≤ α - 1 := by linarith
  have e : capRenyi α p * (sFrac G a k + 2 * (D + 1) ^ R * a) * Fintype.card V =
      Fintype.card V * capRenyi α p * (sFrac G a k + 2 * (D + 1) ^ R * a) := by ring
  rw [e] at h
  exact mul_le_mul_of_nonneg_left (by linarith) hα1

/-- The cost of `M = ⌈t⌉ + 1` messages: `log₂ M ≤ log₂ t + 2` for `t ≥ 1`. -/
theorem logb_ceil_add_one_le {t : ℝ} (ht : 1 ≤ t) :
    Real.logb 2 ((⌈t⌉₊ + 1 : ℕ) : ℝ) ≤ Real.logb 2 t + 2 := by
  have h1 : ((⌈t⌉₊ + 1 : ℕ) : ℝ) ≤ 4 * t := by
    push_cast
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ t)
    linarith
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_mul (by norm_num) (by linarith)] at h2
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  linarith

/-- `log₂ (⌈2^L n⌉ + 1) ≤ L + log₂ n + 2` for `L ≥ 0` and `n ≥ 1`. -/
theorem logb_messages_le {L n : ℝ} (hL : 0 ≤ L) (hn : 1 ≤ n) :
    Real.logb 2 ((⌈2 ^ L * n⌉₊ + 1 : ℕ) : ℝ) ≤ L + Real.logb 2 n + 2 := by
  have h2L : (1 : ℝ) ≤ 2 ^ L := Real.one_le_rpow (by norm_num) hL
  have h := logb_ceil_add_one_le (by nlinarith : (1 : ℝ) ≤ 2 ^ L * n)
  rw [Real.logb_mul (by positivity) (by linarith), Real.logb_rpow (by norm_num) (by norm_num)]
    at h
  linarith

end Irrev.Repl.Sim
