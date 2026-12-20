import IrrevShareMaskMemory
import IrrevShareEdgeNoise

/-!
# The shift family: entropy-rate ambiguity and prediction

"When does shared randomness change what a graph can hide?", end of the proof of Theorem 10
(section "Attaining both time-asymmetry bounds"):

> Finally `Y = X ⊕ z ⊕ AU ⊕ E` works on either family for the other three optima. The frame law
> is uniform and the memory is at least `C₁ - d/n`. Compare with full renewal for `amb` and use
> Lemma 8 for `risk_α`.

and section "Full pairs" / "The shift family":

> Full renewal has the same panels and its entropy rate per site is larger by `I(X; Y)/n`.
> [...] For any fixed `x`, varying `z` gives all translations of a single law on `n` bits [...]
> All shifts give the predictor identical data. The next lemma thus gives a cost at least
> `(m - H_α(q))/n` [...] the independent pair `(U, E_O)` has entropy `d + m H_α(p)` of order `α`.

The memory part is `Mask.le_memSh_shift`. Here the mask `A` has `k`-wise independent rows, so
every set of at most `k` outputs is uniform given the input: the shift rule and full renewal
(fair coins at every site, `Upper.coinKernel`) have identical panels under the uniform law, and
their entropy rates differ by the memory `I(X; Y)/n ≥ C₁ - d/n`. All the shifts `z` give the
learner the same panels, and at a fixed input their output laws are the translates of
`q = 𝓛(AU ⊕ E)`; Lemma 8 (`le_predRisk_of_masks`, built on `minimax_translates`) gives the cost
`(n - H_α(q))/n ≥ C_α - d/n` since `H_α(q) ≤ d + n H_α(p)` (`renyiEnt_noiseLaw_le`). The rule reads
only the site itself, so all of this holds on every graph (paths and edgeless graphs included),
at every range.

## Main results
* `kWiseFresh_shift`, `localData_shift_eq_coin`: the shift rule has the panels of full renewal.
* `maskKernel_shift`: adding a mask to the outputs of a shift rule shifts it again.
* `shift_gap_attains`, `le_gapSh_shift`: `C₁ - d/n ≤ D_{R,k}(G)` under the bit budget `d`.
* `renyiEnt_shift_le`: `H_α(P_x) ≤ d + n H_α(p)` for the shift rule.
* `predRisk_shared_le`: the risk of shared systems is at most `C_α` (finite).
* `le_predSh_shift`: `C_α - d/n ≤ P_{α,R,k}(G)` under the bit budget `d`, at every order.
* `shift_lower_bounds`: the three lower bounds side by side, `C₁ - d/n ≤ M, D` and
  `C_α - d/n ≤ P_α`, whenever `∑_{j=1}^k C(n, j) < 2^d` (Lemma 7).
-/

noncomputable section

open Finset
open scoped ENNReal

namespace Irrev.Share.Thm10

open Irrev Irrev.Cap Irrev.Network Irrev.Share.Mask

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Identical panels with full renewal -/

section Panels

variable {β : Type} [Fintype β] [DecidableEq β]

/-- With `k`-wise independent rows, every set of at most `k` outputs of `Y = X ⊕ z ⊕ AU ⊕ E` is
uniform given the input. -/
theorem kWiseFresh_shift (z : Observer.Cfg V) {k : ℕ} {A : Matrix V β (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) (p : ℝ) :
    Observer.KWiseFresh k (zK (boolKernel (fun x => x + z)
      (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)))) := by
  rw [zK_boolKernel]
  exact (Observer.kWiseFresh_addKernel_iff _ _).2 (kWiseUniform_noiseLaw hA p)

/-- **Full renewal has the same panels.** Under the uniform law the shift rule and fair coins at
every site have identical local data at budget `k`. -/
theorem localData_shift_eq_coin (z : Observer.Cfg V) {k : ℕ} {A : Matrix V β (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) (p : ℝ) :
    localData k (boolKernel (fun x => x + z) (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)))
      uniformLaw = localData k (Upper.coinKernel (V := V)) uniformLaw :=
  localData_eq_fresh (kWiseFresh_shift z hA p)

end Panels

/-! ## The entropy-rate ambiguity -/

section Gap

variable {β : Type} [Fintype β] [DecidableEq β]

/-- **Compare with full renewal.** On every graph at every range, for a mask with `k`-wise
independent rows and `0 < p < 1`, the shift rule and full renewal are shared systems under the
bit budget `d` with identical panels at budget `k`, and their entropy rates differ by at least
`C₁ - d/n`. -/
theorem shift_gap_attains [Nonempty V] (G : SimpleGraph V) (R : ℕ) (z : Observer.Cfg V) {k : ℕ}
    {A : Matrix V β (ZMod 2)} (hA : Irrev.Matrix.RowsIndependent k A) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ P : Config V → Config V → ℝ,
      IsSharedSystem G R p (bitBudget (Fintype.card β)) P uniformLaw ∧
      IsSharedSystem G R p (bitBudget (Fintype.card β)) (Upper.coinKernel (V := V)) uniformLaw ∧
      localData k P uniformLaw = localData k (Upper.coinKernel (V := V)) uniformLaw ∧
      capAlpha 1 p - Fintype.card β / Fintype.card V ≤
        |entropyRate P uniformLaw - entropyRate (Upper.coinKernel (V := V)) uniformLaw| := by
  set q := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
  have hq : IsLaw q := isLaw_noise A hp0.le hp1.le
  have hst := isStationary_uniform_shift z hq
  have hpos : ∀ x y, 0 < boolKernel (fun x => x + z) q x y := fun x y =>
    noiseLaw_pos A hp0 hp1 _
  refine ⟨boolKernel (fun x => x + z) q,
    isSharedSystem_boolKernel _ (shift_local z) A hp0.le hp1.le hst,
    isSharedSystem_of_isFlipSystem (Upper.isFlipSystem_coin G R hp0.le hp1.le) bitBudget_one,
    localData_shift_eq_coin z hA p, ?_⟩
  have hm := memoryRate_shift_ge A z hp0 hp1
  rw [memoryRate_eq_one_sub hst hpos] at hm
  rw [entropyRate_coin]
  have := neg_abs_le (entropyRate (boolKernel (fun x => x + z) q) uniformLaw - 1)
  linarith

/-- **The entropy-rate ambiguity is attained up to `d/n`.** If `∑_{j=1}^k C(n, j) < 2^d`
(Lemma 7), then on every graph at every range `C₁ - d/n ≤ D_{R,k}(G)` under the bit budget
`d`. -/
theorem le_gapSh_shift [Nonempty V] (G : SimpleGraph V) (R : ℕ) {d k : ℕ}
    (hdk : ∑ j ∈ Icc 1 k, (Fintype.card V).choose j < 2 ^ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    capAlpha 1 p - d / Fintype.card V ≤ gapSh G p (bitBudget d) R k := by
  obtain ⟨A, hA⟩ := exists_rowsIndependent (ι := V) (β := Fin d) (t := k)
    (by simpa only [Fintype.card_fin] using hdk)
  obtain ⟨P, h₁, h₂, hJ, hgap⟩ := shift_gap_attains G R 0 hA hp0 hp1
  simp only [Fintype.card_fin] at h₁ h₂ hgap
  refine hgap.trans (le_csSup ⟨Upper.capOne p, ?_⟩ ⟨P, _, _, _, h₁, h₂, hJ, rfl⟩)
  rintro _ ⟨P₁, π₁, P₂, π₂, g₁, g₂, -, rfl⟩
  exact Edge.abs_entropyRate_sub_le g₁ g₂

end Gap

/-! ## Prediction: all shifts give the same data -/

section Predict

variable {β : Type} [Fintype β] [DecidableEq β]

omit [Fintype V] [DecidableEq V] in
/-- On `𝔽₂` configurations, the bitwise mask is an addition. -/
theorem cz_xorCfg (z y : Config V) : cz (xorCfg z y) = cz y + cz z := by
  funext v
  simp only [cz_apply, xorCfg, Pi.add_apply]
  cases y v <;> cases z v <;> decide

omit [Fintype V] [DecidableEq V] in
/-- Adding the mask `z` to every output of the shift rule by `z₀` gives the shift rule by
`z₀ + z`. -/
theorem maskKernel_shift (z : Config V) (z₀ : Observer.Cfg V) (q : Observer.Cfg V → ℝ) :
    maskKernel z (boolKernel (fun x => x + z₀) q) = boolKernel (fun x => x + (z₀ + cz z)) q := by
  funext x y
  simp only [maskKernel, boolKernel]
  congr 1
  rw [cz_xorCfg]
  funext v
  simp only [Pi.add_apply, Pi.sub_apply]
  generalize cz y v = a
  generalize cz z v = b
  generalize cz x v = c
  generalize z₀ v = e
  revert a b c e
  decide

/-- The output law of the shift rule at one input is a translate of `q`, so
`H_α(P_x) = H_α(q) ≤ d + n H_α(p)`. -/
theorem renyiEnt_shift_le (z : Observer.Cfg V) (A : Matrix V β (ZMod 2)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {α : ℝ≥0∞} (hα : α ≠ 0) (x : Config V) :
    renyiEnt α (boolKernel (fun x => x + z) (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)) x)
      ≤ Fintype.card β + Fintype.card V * renyiEnt α (bitLaw p) := by
  set q := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
  have e : boolKernel (fun x => x + z) q x = q ∘ (cz.trans (Equiv.subRight (cz x + z))) := rfl
  rw [e, renyiEnt_comp_equiv]
  refine (renyiEnt_noiseLaw_le A hp0 hp1 hα).trans ?_
  have hr : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ Fintype.card β := by
    have := LinearMap.finrank_range_le A.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact_mod_cast this
  linarith

/-- The risk of the shared systems is at most `C_α` (the uniform predictor), in particular
finite. -/
theorem predRisk_shared_le [Nonempty V] (G : SimpleGraph V) (R : ℕ) {p : ℝ} (B : SignalBudget)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) {α : ℝ≥0∞} (hα : α ≠ 0) :
    predRisk α (IsSharedSystem G R p B) k ≤ ENNReal.ofReal (capAlpha α p) := by
  have hc := capAlpha_nonneg hp0 hp1 hα
  have h := predRisk_le_of_predictor (k := k) (α := α) (C := IsSharedSystem G R p B)
    (fun _ _ => unifLaw (Config V)) fun P π hP x =>
      ⟨unifLaw_isLaw, Edge.renyiDiv_unifLaw_le hP hα x⟩
  have e : ENNReal.ofReal (Fintype.card V * capAlpha α p) / Fintype.card V =
      ENNReal.ofReal (capAlpha α p) := by
    rw [mul_comm, ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  rwa [e] at h

/-- **Lemma 8 on the shift family.** If `∑_{j=1}^k C(n, j) < 2^d` (Lemma 7), then on every graph
at every range and at every order `0 < α ≤ ∞`, `C_α - d/n ≤ P_{α,R,k}(G)` under the bit budget
`d`. -/
theorem le_predSh_shift [Nonempty V] (G : SimpleGraph V) (R : ℕ) {d k : ℕ}
    (hdk : ∑ j ∈ Icc 1 k, (Fintype.card V).choose j < 2 ^ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {α : ℝ≥0∞} (hα : α ≠ 0) :
    capAlpha α p - d / Fintype.card V ≤ predSh G p (bitBudget d) R k α := by
  obtain ⟨A, hA⟩ := exists_rowsIndependent (ι := V) (β := Fin d) (t := k)
    (by simpa only [Fintype.card_fin] using hdk)
  set q := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
  have hq : IsLaw q := isLaw_noise A hp0.le hp1.le
  set P := boolKernel (fun x => x + 0) q
  have hC : ∀ z, IsSharedSystem G R p (bitBudget d) (maskKernel z P) uniformLaw := by
    intro z
    rw [maskKernel_shift]
    have h := isSharedSystem_boolKernel (G := G) (R := R) _ (shift_local (0 + cz z)) A hp0.le
      hp1.le (isStationary_uniform_shift (0 + cz z) hq)
    simpa only [Fintype.card_fin] using h
  have hF : KFreshOutputs k P := fun x B hB y => by
    rw [cylMass_of_kWiseFresh (kWiseFresh_shift 0 hA p) hB x y, one_div, inv_pow]
  have x : Config V := fun _ => false
  have hx : IsLaw (P x) := ⟨boolKernel_nonneg _ hq x, sum_boolKernel _ hq x⟩
  have h := le_predRisk_of_masks hα hC hF x hx
  have hH := renyiEnt_shift_le 0 A hp0.le hp1.le hα x
  rw [Fintype.card_fin] at hH
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hfin : predRisk α (IsSharedSystem G R p (bitBudget d)) k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (predRisk_shared_le G R _ hp0.le hp1.le k hα)
  have h2 := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal', ENNReal.toReal_natCast] at h2
  unfold predSh
  refine le_trans ?_ h2
  rw [le_div_iff₀ hn]
  have e : (capAlpha α p - d / Fintype.card V) * Fintype.card V =
      Fintype.card V - (d + Fintype.card V * renyiEnt α (bitLaw p)) := by
    unfold capAlpha
    field_simp
    ring
  rw [e]
  exact (sub_le_sub_left hH _).trans (le_max_left _ _)

/-- **The other three optima on the shift family.** If `∑_{j=1}^k C(n, j) < 2^d` (Lemma 7), then
on every graph at every range, under the bit budget `d`: `C₁ - d/n ≤ M_{R,k}(G)`,
`C₁ - d/n ≤ D_{R,k}(G)` and `C_α - d/n ≤ P_{α,R,k}(G)` for every order `0 < α ≤ ∞`. -/
theorem shift_lower_bounds [Nonempty V] (G : SimpleGraph V) (R : ℕ) {d k : ℕ}
    (hdk : ∑ j ∈ Icc 1 k, (Fintype.card V).choose j < 2 ^ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    capAlpha 1 p - d / Fintype.card V ≤ memSh G p (bitBudget d) R k ∧
      capAlpha 1 p - d / Fintype.card V ≤ gapSh G p (bitBudget d) R k ∧
      ∀ α : ℝ≥0∞, α ≠ 0 → capAlpha α p - d / Fintype.card V ≤ predSh G p (bitBudget d) R k α :=
  ⟨le_memSh_shift G R hdk hp0 hp1, le_gapSh_shift G R hdk hp0 hp1,
    fun _ hα => le_predSh_shift G R hdk hp0 hp1 hα⟩

end Predict

end Irrev.Share.Thm10
