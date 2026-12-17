import IrrevCapPredSensor

/-! # The prediction lower bound (16) for the rules (12)

`capacity.tex`, "A translation argument for every order": "Take Cycle and add any fixed mask
`z ∈ 𝔽ⁿ` to every output. [...] For fixed `x` the collection of conditional output laws contains
every translate of a distribution `μ` with three independent `q` words and fair remaining
coordinates."

The rules (12) act on three groups of `m` sites (`Fin 3 × ι`) and on the remaining sites `Rst`,
which are reset to fair bits: `Y = σ X + Z` with `σ` a permutation of the sites of the groups
(the identity for Copy, the shift of the groups for Cycle), three independent noise words
`Zᵢ ∼ q`, and fair bits on `Rst`. Here `q = noiseLaw A (bernProd p)` is the law of `AU ⊕ E`.

## Main results
* `ruleKernel_apply`: every output law of the rule is a translate of `tripleLaw Rst q`.
* `kWiseFresh_ruleKernel_noise`: with `k`-wise independent rows of `A`, the rule is `k`-wise
  fresh ("Every projection onto at most `k` coordinates is uniform by row independence").
* `sensorRisk_ge_eq16_rule`, `sensorRiskAt_ge_eq16_rule`: (16) for the rule, the learner
  receiving all movable-sensor laws.
* `predRisk_ge_eq16_rule`: (16) for the rule written on `Bool` configurations, the learner
  receiving the panel data `J_k`.
* Non-vacuity: the masks of the rule are uniformly stationary Markov kernels
  (`isUnifMarkov_maskCfg_ruleKernel`, `isUnifStationary_maskKernel_rule`), and with the all-ones
  column the bound is positive for every order (`sensorRisk_pos`, `sensorRiskAt_pos`,
  `predRisk_pos`), and at order `∞` with flips of rate `1/4` (`sensorRisk_top_pos`,
  `sensorRiskAt_top_pos`, `predRisk_top_pos`).
-/

noncomputable section

namespace Irrev.Cap

open Finset Predict Irrev.Observer
open scoped ENNReal

/-! ### The sites of the rules (12) -/

section Split

variable (ι Rst : Type)

/-- A state on the sites `(Fin 3 × ι) ⊕ Rst` as its three group words and its reset bits. -/
def cfgSplit : Cfg ((Fin 3 × ι) ⊕ Rst) ≃ (Fin 3 → ι → ZMod 2) × (Rst → ZMod 2) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.curry _ _ _).prodCongr (Equiv.refl _))

variable {ι Rst}

theorem cfgSplit_apply (z : Cfg ((Fin 3 × ι) ⊕ Rst)) :
    cfgSplit ι Rst z = (fun i w => z (.inl (i, w)), fun r => z (.inr r)) :=
  rfl

variable [Fintype ι] [DecidableEq ι] [Fintype Rst] [DecidableEq Rst]

omit [DecidableEq ι] [DecidableEq Rst] in
theorem card_ruleSites :
    Fintype.card ((Fin 3 × ι) ⊕ Rst) = 3 * Fintype.card ι + Fintype.card Rst := by
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- Three independent words of law `q` and fair reset bits form the law `tripleLaw Rst q`. -/
theorem sumLaw_blockLaw_eq_tripleLaw (q : Cfg ι → ℝ) :
    sumLaw (blockLaw fun _ : Fin 3 => q) (Observer.uniformLaw Rst) =
      tripleLaw Rst q ∘ cfgSplit ι Rst := by
  funext z
  simp only [sumLaw, blockLaw, Function.comp_apply, cfgSplit_apply, tripleLaw, pairLaw, piLaw,
    unifLaw, Observer.uniformLaw]
  congr 1
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]

theorem isProbLaw_sumLaw_blockLaw {q : Cfg ι → ℝ} (hq : IsLaw q) :
    IsProbLaw (sumLaw (blockLaw fun _ : Fin 3 => q) (Observer.uniformLaw Rst)) := by
  rw [sumLaw_blockLaw_eq_tripleLaw]
  have h := tripleLaw_isLaw (Rst := Rst) hq
  exact ⟨fun z => h.nonneg _, by rw [← h.sum_eq_one]; exact Equiv.sum_comp (cfgSplit ι Rst) _⟩

end Split

/-! ### The rules -/

section Rule

variable {ι Rst : Type} [Fintype ι] [DecidableEq ι] [Fintype Rst] [DecidableEq Rst]

variable (Rst) in
/-- The rules (12) with reset sites: `Y = σ X + Z` with `σ = sitePerm τ` on the groups (`τ` the
identity for Copy, the shift `(i, w) ↦ (i - 1, w)` for Cycle), three independent noise words of
law `q`, and the reset sites `Rst` redrawn as fair bits. -/
def ruleKernel (τ : Fin 3 × ι ≃ Fin 3 × ι) (q : Cfg ι → ℝ) :
    Cfg ((Fin 3 × ι) ⊕ Rst) → Cfg ((Fin 3 × ι) ⊕ Rst) → ℝ :=
  addKernel ⇑(sitePerm (τ.sumCongr (Equiv.refl Rst)))
    (sumLaw (blockLaw fun _ : Fin 3 => q) (Observer.uniformLaw Rst))

variable (ι) in
/-- The shift of the groups of Cycle: `Yᵢ = X_{i-1} ⊕ Zᵢ`. -/
def cycleShift : Fin 3 × ι ≃ Fin 3 × ι := (Equiv.subRight (1 : Fin 3)).prodCongr (Equiv.refl ι)

omit [Fintype ι] [DecidableEq ι] [Fintype Rst] [DecidableEq Rst] in
theorem cycle_apply (x : Cfg ((Fin 3 × ι) ⊕ Rst)) (i : Fin 3) (w : ι) :
    sitePerm ((cycleShift ι).sumCongr (Equiv.refl Rst)) x (.inl (i, w)) = x (.inl (i - 1, w)) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Every output law of the rule is a translate of `tripleLaw Rst q`. -/
theorem ruleKernel_apply (τ : Fin 3 × ι ≃ Fin 3 × ι) (q : Cfg ι → ℝ) (x : Cfg ((Fin 3 × ι) ⊕ Rst)) :
    ruleKernel Rst τ q x = tripleLaw Rst q ∘
      ((Equiv.subRight (sitePerm (τ.sumCongr (Equiv.refl Rst)) x)).trans (cfgSplit ι Rst)) := by
  rw [ruleKernel, sumLaw_blockLaw_eq_tripleLaw]
  rfl

theorem kWiseFresh_ruleKernel {k : ℕ} (τ : Fin 3 × ι ≃ Fin 3 × ι) {q : Cfg ι → ℝ}
    (hq : KWiseUniform k q) : KWiseFresh k (ruleKernel Rst τ q) :=
  (reset_kWiseFresh (R := Rst) τ (kWiseUniform_blockLaw fun _ => hq)).1

/-- `k`-wise independent rows make the noise word `AU ⊕ E` `k`-wise uniform. -/
theorem kWiseUniform_noiseLaw {β : Type} [Fintype β] [DecidableEq β] {k : ℕ}
    {A : Matrix ι β (ZMod 2)} (hA : Matrix.RowsIndependent k A) (p : ℝ) :
    KWiseUniform k (Matrix.noiseLaw A (Matrix.bernProd p)) :=
  kWiseUniform_iff_inv.2 (Matrix.noiseLaw_bernProd_kWiseUniform hA p)

theorem kWiseFresh_ruleKernel_noise {β : Type} [Fintype β] [DecidableEq β] {k : ℕ}
    (τ : Fin 3 × ι ≃ Fin 3 × ι) {A : Matrix ι β (ZMod 2)} (hA : Matrix.RowsIndependent k A)
    (p : ℝ) : KWiseFresh k (ruleKernel Rst τ (Matrix.noiseLaw A (Matrix.bernProd p))) :=
  kWiseFresh_ruleKernel τ (kWiseUniform_noiseLaw hA p)

theorem isLaw_noiseLaw {β : Type} [Fintype β] [DecidableEq β] (A : Matrix ι β (ZMod 2)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsLaw (Matrix.noiseLaw A (Matrix.bernProd p)) :=
  isLaw_of_isProb (Matrix.noiseLaw_isProb A (Matrix.bernProd_isProb hp0 hp1))

end Rule

/-! ### Masks of additive rules -/

section Masks

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A mask added to the output of `Y = σ X + Z` gives `Y = (σ X + z) + Z`. -/
theorem maskCfg_addKernel (z : Cfg V) (σ : Cfg V → Cfg V) (q : Cfg V → ℝ) :
    maskCfg z (addKernel σ q) = addKernel (fun x => σ x + z) q := by
  funext x y
  simp only [maskCfg, addKernel, sub_sub, add_comm z]

/-- Markov kernels with the uniform law stationary. -/
def IsUnifMarkov (P : Cfg V → Cfg V → ℝ) : Prop :=
  IsMarkovKernel P ∧ UniformStationary P

/-- Uniformly stationary Markov kernels with their uniform stationary law. -/
def IsUnifMarkovSys (P : Cfg V → Cfg V → ℝ) (π : Cfg V → ℝ) : Prop :=
  IsUnifMarkov P ∧ π = Observer.uniformLaw V

/-- The masks of `Y = σ X + Z`, `σ` a bijection, are uniformly stationary Markov kernels. -/
theorem isUnifMarkov_maskCfg_addKernel (σ : Cfg V ≃ Cfg V) {q : Cfg V → ℝ} (hq : IsProbLaw q)
    (z : Cfg V) : IsUnifMarkov (maskCfg z (addKernel ⇑σ q)) := by
  refine ⟨?_, uniformStationary_maskCfg (uniformStationary_addKernel σ hq.2) z⟩
  rw [maskCfg_addKernel]
  exact isMarkovKernel_addKernel _ hq

theorem isUnifMarkov_maskCfg_ruleKernel {ι Rst : Type} [Fintype ι] [DecidableEq ι] [Fintype Rst]
    [DecidableEq Rst] (τ : Fin 3 × ι ≃ Fin 3 × ι) {q : Cfg ι → ℝ} (hq : IsLaw q)
    (z : Cfg ((Fin 3 × ι) ⊕ Rst)) : IsUnifMarkov (maskCfg z (ruleKernel Rst τ q)) :=
  isUnifMarkov_maskCfg_addKernel (sitePerm (τ.sumCongr (Equiv.refl Rst))).toEquiv
    (isProbLaw_sumLaw_blockLaw hq) z

end Masks

/-! ### Eq. (16) for the rules, with all movable-sensor laws -/

section Sensor

variable {ι β Rst : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype β] [DecidableEq β]
  [Fintype Rst] [DecidableEq Rst]

/-- **Eq. (16) for the rules (12), with all movable-sensor laws.** For any class containing the
masks of the rule with noise `AU ⊕ E` (`A` with `k`-wise independent rows and image of dimension
`d ≤ η m`), the risk (3) is at least `(3m/n)(C_α - η)`, with `n = 3m + |Rst|`. -/
theorem sensorRisk_ge_eq16_rule {α : ℝ≥0∞} (hα : α ≠ 0) {k : ℕ} (τ : Fin 3 × ι ≃ Fin 3 × ι)
    (A : Matrix ι β (ZMod 2)) (hA : Matrix.RowsIndependent k A) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {C : (Cfg ((Fin 3 × ι) ⊕ Rst) → Cfg ((Fin 3 × ι) ⊕ Rst) → ℝ) → Prop}
    (hC : ∀ z, C (maskCfg z (ruleKernel Rst τ (Matrix.noiseLaw A (Matrix.bernProd p))))) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / Fintype.card ((Fin 3 × ι) ⊕ Rst) * (capAlpha α p - η)) ≤
      sensorRisk α C k :=
  sensorRisk_ge_eq16 hα hC (kWiseFresh_ruleKernel_noise τ hA p) 0 _ A hp0 hp1
    (ruleKernel_apply τ _ 0) hd

/-- Eq. (16) over all uniformly stationary Markov kernels. -/
theorem sensorRisk_unifMarkov_ge_eq16 {α : ℝ≥0∞} (hα : α ≠ 0) {k : ℕ}
    (τ : Fin 3 × ι ≃ Fin 3 × ι) (A : Matrix ι β (ZMod 2)) (hA : Matrix.RowsIndependent k A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / Fintype.card ((Fin 3 × ι) ⊕ Rst) * (capAlpha α p - η)) ≤
      sensorRisk α (IsUnifMarkov (V := (Fin 3 × ι) ⊕ Rst)) k :=
  sensorRisk_ge_eq16_rule hα τ A hA hp0 hp1
    (fun z => isUnifMarkov_maskCfg_ruleKernel τ (isLaw_noiseLaw A hp0 hp1) z) hd

/-- **Eq. (16) for the rules (12), with all movable-sensor laws of the stationary movie.** -/
theorem sensorRiskAt_ge_eq16_rule {α : ℝ≥0∞} (hα : α ≠ 0) {k : ℕ} (τ : Fin 3 × ι ≃ Fin 3 × ι)
    (A : Matrix ι β (ZMod 2)) (hA : Matrix.RowsIndependent k A) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    {C : (Cfg ((Fin 3 × ι) ⊕ Rst) → Cfg ((Fin 3 × ι) ⊕ Rst) → ℝ) → (Cfg ((Fin 3 × ι) ⊕ Rst) → ℝ) →
      Prop}
    (hC : ∀ z, C (maskCfg z (ruleKernel Rst τ (Matrix.noiseLaw A (Matrix.bernProd p))))
      (Observer.uniformLaw _)) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / Fintype.card ((Fin 3 × ι) ⊕ Rst) * (capAlpha α p - η)) ≤
      sensorRiskAt α C k :=
  sensorRiskAt_ge_eq16 hα hC (kWiseFresh_ruleKernel_noise τ hA p) 0 _ A hp0 hp1
    (ruleKernel_apply τ _ 0) hd

/-- Eq. (16) over all uniformly stationary Markov kernels, with the stationary movie. -/
theorem sensorRiskAt_unifMarkov_ge_eq16 {α : ℝ≥0∞} (hα : α ≠ 0) {k : ℕ}
    (τ : Fin 3 × ι ≃ Fin 3 × ι) (A : Matrix ι β (ZMod 2)) (hA : Matrix.RowsIndependent k A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / Fintype.card ((Fin 3 × ι) ⊕ Rst) * (capAlpha α p - η)) ≤
      sensorRiskAt α (IsUnifMarkovSys (V := (Fin 3 × ι) ⊕ Rst)) k :=
  sensorRiskAt_ge_eq16_rule hα τ A hA hp0 hp1
    (fun z => ⟨isUnifMarkov_maskCfg_ruleKernel τ (isLaw_noiseLaw A hp0 hp1) z, rfl⟩) hd

end Sensor

/-! ### Configurations of bits -/

section Bool

/-- The bits `false, true` as `0, 1 : ZMod 2`. -/
def boolZ : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv b := by cases b <;> rfl
  right_inv a := by rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl | rfl <;> rfl

theorem boolZ_xor (a b : Bool) : boolZ (xor a b) = boolZ a - boolZ b := by
  cases a <;> cases b <;> decide

variable {V : Type} [Fintype V] [DecidableEq V]

variable (V) in
/-- A configuration of bits as a state over `ZMod 2`. -/
def cfgOfConfig : Config V ≃ Cfg V := Equiv.piCongrRight fun _ => boolZ

omit [Fintype V] [DecidableEq V] in
theorem cfgOfConfig_apply (x : Config V) (v : V) : cfgOfConfig V x v = boolZ (x v) :=
  rfl

/-- A kernel on states over `ZMod 2` read on configurations of bits. -/
def kernelOfCfg (P : Cfg V → Cfg V → ℝ) : Config V → Config V → ℝ :=
  fun x y => P (cfgOfConfig V x) (cfgOfConfig V y)

theorem cylMass_kernelOfCfg (P : Cfg V → Cfg V → ℝ) (x : Config V) (B : Finset V)
    (y : Config V) :
    Positive.cylMass (kernelOfCfg P) x B y =
      Observer.cylMass (P (cfgOfConfig V x)) B (cfgOfConfig V y) := by
  unfold Positive.cylMass Observer.cylMass cyl kernelOfCfg
  rw [sum_filter]
  refine Fintype.sum_equiv (cfgOfConfig V) _ _ fun y' => ?_
  have h : Agree B y' y ↔ ∀ v ∈ B, cfgOfConfig V y' v = cfgOfConfig V y v := by
    simp only [Agree, cfgOfConfig_apply, Equiv.apply_eq_iff_eq]
  exact if_congr h rfl rfl

/-- `k`-wise fresh kernels have `k`-fresh outputs on configurations of bits. -/
theorem kFreshOutputs_kernelOfCfg {k : ℕ} {P : Cfg V → Cfg V → ℝ} (hP : KWiseFresh k P) :
    KFreshOutputs k (kernelOfCfg P) := fun x B hB y => by
  rw [cylMass_kernelOfCfg, hP _ B hB, one_div, inv_pow]

omit [Fintype V] [DecidableEq V] in
/-- The masks of configurations of bits are the masks of states. -/
theorem maskKernel_kernelOfCfg (z : Config V) (P : Cfg V → Cfg V → ℝ) :
    maskKernel z (kernelOfCfg P) = kernelOfCfg (maskCfg (cfgOfConfig V z) P) := by
  funext x y
  simp only [maskKernel, kernelOfCfg, maskCfg]
  congr 1
  funext v
  simp only [xorCfg, cfgOfConfig_apply, Pi.sub_apply, boolZ_xor]

theorem isLaw_uniformLaw : IsLaw (Irrev.uniformLaw : Config V → ℝ) where
  nonneg _ := by unfold Irrev.uniformLaw; positivity
  sum_eq_one := by
    simp only [Irrev.uniformLaw, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)

/-- Uniform stationarity carries over to configurations of bits. -/
theorem isStationary_kernelOfCfg {P : Cfg V → Cfg V → ℝ} (hP : UniformStationary P) :
    IsStationary (kernelOfCfg P) Irrev.uniformLaw where
  isLaw := isLaw_uniformLaw
  invariant y := by
    have h := hP (cfgOfConfig V y)
    simp only [Observer.uniformLaw, one_div, inv_pow] at h
    simp only [Irrev.uniformLaw, kernelOfCfg]
    exact (Equiv.sum_comp (cfgOfConfig V)
      (fun x' => ((2 : ℝ) ^ Fintype.card V)⁻¹ * P x' (cfgOfConfig V y))).trans h

/-- Systems whose stationary law is uniform. -/
def IsUnifStationary : SystemClass V := fun P π => IsStationary P π ∧ π = Irrev.uniformLaw

theorem isUnifStationary_maskKernel {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : IsUnifStationary P π) (z : Config V) : IsUnifStationary (maskKernel z P) π := by
  obtain ⟨hs, rfl⟩ := h
  exact ⟨isStationary_maskKernel_uniform hs z, rfl⟩

end Bool

/-! ### Eq. (16) for the rules, with the panel data -/

section Panels

variable {ι β Rst : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype β] [DecidableEq β]
  [Fintype Rst] [DecidableEq Rst]

/-- **Eq. (16) for the rules (12), with the panel data `J_k`.** The rule is read on
configurations of bits; for any class containing its masks (with some common stationary law `π`)
the risk (3) is at least `(3m/n)(C_α - η)`. -/
theorem predRisk_ge_eq16_rule {α : ℝ≥0∞} (hα : α ≠ 0) {k : ℕ} (τ : Fin 3 × ι ≃ Fin 3 × ι)
    (A : Matrix ι β (ZMod 2)) (hA : Matrix.RowsIndependent k A) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {C : SystemClass ((Fin 3 × ι) ⊕ Rst)} {π : Config ((Fin 3 × ι) ⊕ Rst) → ℝ}
    (hC : ∀ z, C (maskKernel z
      (kernelOfCfg (ruleKernel Rst τ (Matrix.noiseLaw A (Matrix.bernProd p))))) π) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / Fintype.card ((Fin 3 × ι) ⊕ Rst) * (capAlpha α p - η)) ≤
      predRisk α C k := by
  let x : Config ((Fin 3 × ι) ⊕ Rst) := fun _ => false
  refine predRisk_ge_eq16 hα hC (kFreshOutputs_kernelOfCfg (kWiseFresh_ruleKernel_noise τ hA p)) x
    ((cfgOfConfig _).trans ((Equiv.subRight (sitePerm (τ.sumCongr (Equiv.refl Rst))
      (cfgOfConfig _ x))).trans (cfgSplit ι Rst))) A hp0 hp1 ?_ hd
  funext y
  show ruleKernel Rst τ (Matrix.noiseLaw A (Matrix.bernProd p)) (cfgOfConfig _ x)
    (cfgOfConfig _ y) = _
  rw [ruleKernel_apply]
  rfl

/-- Eq. (16) over all systems with uniform stationary law. -/
theorem predRisk_unifStationary_ge_eq16 {α : ℝ≥0∞} (hα : α ≠ 0) {k : ℕ}
    (τ : Fin 3 × ι ≃ Fin 3 × ι) (A : Matrix ι β (ZMod 2)) (hA : Matrix.RowsIndependent k A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / Fintype.card ((Fin 3 × ι) ⊕ Rst) * (capAlpha α p - η)) ≤
      predRisk α (IsUnifStationary (V := (Fin 3 × ι) ⊕ Rst)) k := by
  refine predRisk_ge_eq16_rule hα τ A hA hp0 hp1 (π := Irrev.uniformLaw) (fun z => ?_) hd
  refine isUnifStationary_maskKernel ⟨isStationary_kernelOfCfg ?_, rfl⟩ z
  exact uniformStationary_addKernel (sitePerm (τ.sumCongr (Equiv.refl Rst))).toEquiv
    (isProbLaw_sumLaw_blockLaw (isLaw_noiseLaw A hp0 hp1)).2

end Panels

/-! ### Non-vacuity -/

section Example

/-- The all-ones column. -/
def onesCol (ι : Type) : Matrix ι (Fin 1) (ZMod 2) := fun _ _ => 1

theorem rowsIndependent_onesCol {ι : Type} [Fintype ι] [DecidableEq ι] :
    Matrix.RowsIndependent 1 (onesCol ι) := by
  intro S hS
  have : Subsingleton S := Finset.card_le_one_iff_subsingleton_coe.1 hS
  rw [linearIndependent_subsingleton_index_iff]
  intro i h
  have h0 := congrFun h 0
  simp [onesCol] at h0

theorem finrank_onesCol_le (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (Module.finrank (ZMod 2) (LinearMap.range (onesCol ι).mulVecLin) : ℝ) ≤
      1 / Fintype.card ι * Fintype.card ι := by
  have h := Matrix.finrank_range_le (onesCol ι)
  rw [Fintype.card_fin] at h
  rw [one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  exact_mod_cast h

/-- The bit of rate `0` has entropy `0`, so `C_α(0) = 1`. -/
theorem capAlpha_zero {α : ℝ≥0∞} (hα : α ≠ 0) : capAlpha α 0 = 1 := by
  rw [capAlpha, renyiEnt_of_flat (bitLaw_isLaw le_rfl zero_le_one) one_pos
    (fun b => by unfold bitLaw; split_ifs <;> simp) hα, Real.logb_one, neg_zero, sub_zero]

theorem quarter_lt_capAlpha_top : (1 : ℝ) / 4 < capAlpha ⊤ (1 / 4) := by
  rw [capAlpha_top (by norm_num)]
  have h1 : Real.logb 2 ((3 / 2 : ℝ) ^ 4) = 4 * Real.logb 2 (3 / 2) := by
    rw [Real.logb_pow]; norm_num
  have h2 : (1 : ℝ) < Real.logb 2 ((3 / 2 : ℝ) ^ 4) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  norm_num
  linarith

/-- The sites of the examples: three groups of four sites, no reset sites. -/
abbrev ExSites := (Fin 3 × Fin 4) ⊕ Empty

theorem bound_pos {c : ℝ} (hc : 1 / 4 < c) :
    0 < ENNReal.ofReal (3 * Fintype.card (Fin 4) / Fintype.card ExSites * (c - 1 / 4)) := by
  rw [ENNReal.ofReal_pos]
  refine mul_pos (by simp) (by linarith)

/-- **Non-vacuity, every order.** With the all-ones column (`k = 1`, `d ≤ 1`) and no flips, the
risk with all movable-sensor laws at budget one is positive over the uniformly stationary Markov
kernels on twelve sites. -/
theorem sensorRisk_pos {α : ℝ≥0∞} (hα : α ≠ 0) : 0 < sensorRisk α (V := ExSites) IsUnifMarkov 1 :=
  (bound_pos (c := capAlpha α 0) (by rw [capAlpha_zero hα]; norm_num)).trans_le
    (sensorRisk_unifMarkov_ge_eq16 hα (cycleShift (Fin 4)) _ rowsIndependent_onesCol le_rfl
      zero_le_one (finrank_onesCol_le _))

/-- **Non-vacuity, order `∞`, flips of rate `1/4`.** -/
theorem sensorRisk_top_pos : 0 < sensorRisk ⊤ (V := ExSites) IsUnifMarkov 1 :=
  (bound_pos quarter_lt_capAlpha_top).trans_le
    (sensorRisk_unifMarkov_ge_eq16 ENNReal.top_ne_zero (cycleShift (Fin 4)) _
      rowsIndependent_onesCol (p := 1 / 4) (by norm_num) (by norm_num) (finrank_onesCol_le _))

/-- **Non-vacuity with the stationary movie, every order.** -/
theorem sensorRiskAt_pos {α : ℝ≥0∞} (hα : α ≠ 0) :
    0 < sensorRiskAt α (IsUnifMarkovSys (V := ExSites)) 1 :=
  (bound_pos (c := capAlpha α 0) (by rw [capAlpha_zero hα]; norm_num)).trans_le
    (sensorRiskAt_unifMarkov_ge_eq16 hα (cycleShift (Fin 4)) _ rowsIndependent_onesCol le_rfl
      zero_le_one (finrank_onesCol_le _))

/-- **Non-vacuity with the stationary movie, order `∞`, flips of rate `1/4`.** -/
theorem sensorRiskAt_top_pos : 0 < sensorRiskAt ⊤ (IsUnifMarkovSys (V := ExSites)) 1 :=
  (bound_pos quarter_lt_capAlpha_top).trans_le
    (sensorRiskAt_unifMarkov_ge_eq16 ENNReal.top_ne_zero (cycleShift (Fin 4)) _
      rowsIndependent_onesCol (p := 1 / 4) (by norm_num) (by norm_num) (finrank_onesCol_le _))

/-- **Non-vacuity with the panel data, every order.** -/
theorem predRisk_pos {α : ℝ≥0∞} (hα : α ≠ 0) :
    0 < predRisk α (IsUnifStationary (V := ExSites)) 1 :=
  (bound_pos (c := capAlpha α 0) (by rw [capAlpha_zero hα]; norm_num)).trans_le
    (predRisk_unifStationary_ge_eq16 hα (cycleShift (Fin 4)) _ rowsIndependent_onesCol le_rfl
      zero_le_one (finrank_onesCol_le _))

/-- **Non-vacuity with the panel data, order `∞`, flips of rate `1/4`.** -/
theorem predRisk_top_pos : 0 < predRisk ⊤ (IsUnifStationary (V := ExSites)) 1 :=
  (bound_pos quarter_lt_capAlpha_top).trans_le
    (predRisk_unifStationary_ge_eq16 ENNReal.top_ne_zero (cycleShift (Fin 4)) _
      rowsIndependent_onesCol (p := 1 / 4) (by norm_num) (by norm_num) (finrank_onesCol_le _))

end Example

end Irrev.Cap
