import IrrevCapPredMinimax

/-! # The minimax prediction risk (3) and the translation lower bound

`capacity.tex`, eq. (3):
`P_{α,R,k}(G) = inf_{Q̂} sup_{P in (1)} max_x D_α(P_x ‖ Q̂_x(J_k)) / n`,
and the first paragraph of "A translation argument for every order":

> Take Cycle and add any fixed mask `z ∈ 𝔽^n` to every output. [...] Uniform stationarity and
> all coin records are preserved. For fixed `x` the collection of conditional output laws
> contains every translate of a distribution `μ` [...].

## Definitions
* `minimaxRisk α n C ker obs`: the abstract form of (3). Systems `s : S` of a class `C` have
  kernels `ker s : X → Ω → ℝ` and give the learner the data `obs s : D`; a predictor maps the
  data to one law per input; the risk is `inf_pred sup_{s ∈ C} sup_x D_α(ker s x ‖ pred (obs s) x)
  / n`, in `ℝ≥0∞`.
* `predRisk α C k`: eq. (3) for a class `C : SystemClass V` of pairs (kernel, stationary law) on
  the sites `V`, the learner receiving the local data `J_k = localData k P π` of `IrrevModel`.
* `xorCfg z y` (bitwise `y ⊕ z`), `maskKernel z P` (the mask `z` added to every output),
  `maskDyn` (the same at the level of the rule (1)).
* `KFreshOutputs k P`: every set of at most `k` next sites is uniform given the whole current
  state (the property of Copy and Cycle in "One matrix, two dynamics and a code").

## Main results
* `le_minimaxRisk_of_translates`: if all systems `s i` of a family share their data and, at some
  input `x`, their laws are the translates `μ ∘ σ i` of one law under a regular family, then
  `(log |Ω| - H_α(μ)) / n ≤ minimaxRisk`. This is the abstract translation lower bound.
* `localData_maskKernel`: masks do not change the local data of a kernel with `k`-fresh outputs.
* `exists_mask_ge` and `le_predRisk_of_masks`: the translation bound for `predRisk`,
  `(n - H_α(P_x)) / n ≤ predRisk α C k`, whenever all masks of `P` are in the class.
* `admissibleUniform_maskKernel`: masks preserve the systems of `IrrevModel` (local rule, positivity,
  noise bound, uniform stationary law).
-/

noncomputable section

namespace Irrev.Cap

open Finset Predict
open scoped ENNReal

/-! ## The abstract minimax risk -/

section Abstract

variable {S X Ω D : Type*} [Fintype Ω]

/-- The minimax risk (3) in abstract form: `inf` over predictors `pred : D → X → Ω → ℝ` (one law
per input) of `sup` over systems `s` of the class `C` and inputs `x` of
`D_α(ker s x ‖ pred (obs s) x) / n`. -/
def minimaxRisk (α : ℝ≥0∞) (n : ℕ) (C : S → Prop) (ker : S → X → Ω → ℝ) (obs : S → D) :
    ℝ≥0∞ :=
  ⨅ pred : {pred : D → X → Ω → ℝ // ∀ d x, IsLaw (pred d x)},
    ⨆ s : {s : S // C s}, ⨆ x, renyiDiv α (ker s.1 x) (pred.1 (obs s.1) x) / n

/-- A predictor with worst-case cost at most `c` bounds the risk by `c / n` (the shape of every
upper bound). -/
theorem minimaxRisk_le {α : ℝ≥0∞} {n : ℕ} {C : S → Prop} {ker : S → X → Ω → ℝ} {obs : S → D}
    (pred : D → X → Ω → ℝ) (hpred : ∀ d x, IsLaw (pred d x)) {c : ℝ≥0∞}
    (h : ∀ s, C s → ∀ x, renyiDiv α (ker s x) (pred (obs s) x) ≤ c) :
    minimaxRisk α n C ker obs ≤ c / n :=
  iInf_le_of_le ⟨pred, hpred⟩ (iSup_le fun s => iSup_le fun x =>
    ENNReal.div_le_div_right (h s.1 s.2 x) _)

/-- A lower bound valid against every predictor bounds the risk from below. -/
theorem le_minimaxRisk {α : ℝ≥0∞} {n : ℕ} {C : S → Prop} {ker : S → X → Ω → ℝ} {obs : S → D}
    {c : ℝ≥0∞}
    (h : ∀ pred : D → X → Ω → ℝ, (∀ d x, IsLaw (pred d x)) →
      ∃ s, C s ∧ ∃ x, c ≤ renyiDiv α (ker s x) (pred (obs s) x)) :
    c / n ≤ minimaxRisk α n C ker obs := by
  refine le_iInf fun pred => ?_
  obtain ⟨s, hs, x, hx⟩ := h pred.1 pred.2
  exact (ENNReal.div_le_div_right hx _).trans
    ((le_iSup (fun x => renyiDiv α (ker s x) (pred.1 (obs s) x) / n) x).trans
      (le_iSup (fun s : {s : S // C s} => ⨆ x, renyiDiv α (ker s.1 x) (pred.1 (obs s.1) x) / n)
        ⟨s, hs⟩))

variable {ι : Type*} [Fintype ι]

/-- **The translation lower bound, abstract form.** Systems `s i` of the class, all giving the
learner the same data, whose output laws at one input `x` are the translates `μ ∘ σ i` of a law
`μ` under a regular family: whatever the predictor, one of them costs at least
`log |Ω| - H_α(μ)` at `x`. -/
theorem exists_ge_of_translates {α : ℝ≥0∞} (hα : α ≠ 0) {ker : S → X → Ω → ℝ} {obs : S → D}
    (s : ι → S) {d : D} (hobs : ∀ i, obs (s i) = d) (x : X) {μ : Ω → ℝ} (hμ : IsLaw μ)
    {σ : ι → Ω → Ω} (hσ : RegularFamily σ) (hker : ∀ i, ker (s i) x = μ ∘ σ i)
    (pred : D → X → Ω → ℝ) (hpred : ∀ d x, IsLaw (pred d x)) :
    ∃ i, ENNReal.ofReal (Real.logb 2 (Fintype.card Ω) - renyiEnt α μ) ≤
      renyiDiv α (ker (s i) x) (pred (obs (s i)) x) := by
  obtain ⟨i, hi⟩ := exists_translate_ge hσ hμ (hpred d x) hα
  exact ⟨i, by rw [hker i, hobs i]; exact hi⟩

/-- **The translation lower bound for the risk (3), abstract form.** -/
theorem le_minimaxRisk_of_translates {α : ℝ≥0∞} (hα : α ≠ 0) (n : ℕ) {C : S → Prop}
    {ker : S → X → Ω → ℝ} {obs : S → D} (s : ι → S) (hC : ∀ i, C (s i)) {d : D}
    (hobs : ∀ i, obs (s i) = d) (x : X) {μ : Ω → ℝ} (hμ : IsLaw μ) {σ : ι → Ω → Ω}
    (hσ : RegularFamily σ) (hker : ∀ i, ker (s i) x = μ ∘ σ i) :
    ENNReal.ofReal (Real.logb 2 (Fintype.card Ω) - renyiEnt α μ) / n ≤
      minimaxRisk α n C ker obs :=
  le_minimaxRisk fun pred hpred => by
    obtain ⟨i, hi⟩ := exists_ge_of_translates hα s hobs x hμ hσ hker pred hpred
    exact ⟨s i, hC i, x, hi⟩

end Abstract

/-! ## Masks on Boolean configurations -/

section Masks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bitwise `y ⊕ z`. -/
def xorCfg (z y : Config V) : Config V := fun v => xor (y v) (z v)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem xorCfg_xorCfg (z y : Config V) : xorCfg z (xorCfg z y) = y := by
  funext v; simp only [xorCfg]; cases y v <;> cases z v <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem xorCfg_bijective (z : Config V) : Function.Bijective (xorCfg z) :=
  Function.Involutive.bijective (xorCfg_xorCfg z)

omit [Fintype V] [DecidableEq V] in
theorem agree_xorCfg {C : Finset V} {z y y' : Config V} :
    Agree C (xorCfg z y') y ↔ Agree C y' (xorCfg z y) := by
  unfold Agree xorCfg
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  cases y v <;> cases y' v <;> cases z v <;> simp

omit [Fintype V] in
theorem xorCfg_flipAt (z y : Config V) (v : V) :
    xorCfg z (flipAt y v) = flipAt (xorCfg z y) v := by
  funext w
  by_cases h : w = v
  · subst h; simp only [xorCfg, flipAt, Function.update_self]; cases y w <;> cases z w <;> rfl
  · simp [xorCfg, flipAt, Function.update_of_ne h]

/-- The kernel with the mask `z` added to every output: `P^z(y | x) = P(y ⊕ z | x)`. Since the
final flips are additive, adding the mask before or after them gives this same kernel. -/
def maskKernel (z : Config V) (P : Config V → Config V → ℝ) : Config V → Config V → ℝ :=
  fun x y => P x (xorCfg z y)

omit [Fintype V] [DecidableEq V] in
/-- The masks of `P` are a regular family of translates of each output law. -/
theorem maskKernel_apply_eq_comp (z : Config V) (P : Config V → Config V → ℝ) (x : Config V) :
    maskKernel z P x = P x ∘ (fun y v => xor (y v) (z v)) := rfl

/-- Masking `y` amounts to masking the cylinder: `Pr^z[Y_C = y_C | x] = Pr[Y_C = (y ⊕ z)_C | x]`. -/
theorem cylMass_maskKernel (z : Config V) (P : Config V → Config V → ℝ) (x : Config V)
    (C : Finset V) (y : Config V) :
    Positive.cylMass (maskKernel z P) x C y = Positive.cylMass P x C (xorCfg z y) := by
  unfold Positive.cylMass maskKernel
  have := (xorCfg_bijective z).sum_comp
    (fun y' => if Agree C (xorCfg z y') y then P x y' else 0)
  simp only [xorCfg_xorCfg] at this
  rw [this]
  exact sum_congr rfl fun y' _ => by simp only [agree_xorCfg]

/-- Every set of at most `k` next sites is uniform given the whole current state. -/
def KFreshOutputs (k : ℕ) (P : Config V → Config V → ℝ) : Prop :=
  ∀ x (B : Finset V), B.card ≤ k → ∀ y, Positive.cylMass P x B y = ((2 : ℝ) ^ B.card)⁻¹

theorem kFreshOutputs_maskKernel {k : ℕ} {P : Config V → Config V → ℝ} (hP : KFreshOutputs k P)
    (z : Config V) : KFreshOutputs k (maskKernel z P) := fun x B hB y => by
  rw [cylMass_maskKernel]; exact hP x B hB _

/-- Masks are invisible to the local data: a kernel with `k`-fresh outputs and all its masks
have the same panels `J_B`, `|B| ≤ k`, for any common stationary law. -/
theorem localData_maskKernel {k : ℕ} {P : Config V → Config V → ℝ} (hP : KFreshOutputs k P)
    (z : Config V) (π : Config V → ℝ) : localData k (maskKernel z P) π = localData k P π :=
  Positive.localData_eq_of_cylMass_eq fun B hB x y => by
    rw [kFreshOutputs_maskKernel hP z x B hB y, hP x B hB y]

/-! ### Masks preserve the systems -/

/-- The rule (1) with the mask `z` added to every output. -/
def maskDyn {G : SimpleGraph V} {R : ℕ} (S : LocalDynamics G R) (z : Config V) :
    LocalDynamics G R where
  W := S.W
  μ := S.μ
  μ_nonneg := S.μ_nonneg
  μ_sum := S.μ_sum
  f v x u := xor (S.f v x u) (z v)
  isLocal v x x' u u' hx hu := by
    show xor (S.f v x u) (z v) = xor (S.f v x' u') (z v)
    rw [S.isLocal v x x' u u' hx hu]

theorem kernel_maskDyn {G : SimpleGraph V} {R : ℕ} (S : LocalDynamics G R)
    (z : Config V) : (maskDyn S z).kernel = maskKernel z S.kernel := by
  funext x y
  unfold LocalDynamics.kernel maskKernel
  refine sum_congr rfl fun u _ => ?_
  have hout : (maskDyn S z).out x u = xorCfg z (S.out x u) := rfl
  have hw : (maskDyn S z).weight u = S.weight u := rfl
  rw [hout, hw]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h, xorCfg_xorCfg]
  · intro h; rw [h, xorCfg_xorCfg]

theorem isLocalKernel_maskKernel {G : SimpleGraph V} {R : ℕ} {P : Config V → Config V → ℝ}
    (h : IsLocalKernel G R P) (z : Config V) : IsLocalKernel G R (maskKernel z P) := by
  obtain ⟨S, rfl⟩ := h
  exact ⟨maskDyn S z, kernel_maskDyn S z⟩

omit [Fintype V] in
theorem noiseBound_maskKernel {η : ℝ} {P : Config V → Config V → ℝ} (h : NoiseBound η P)
    (z : Config V) : NoiseBound η (maskKernel z P) := fun x y v => by
  unfold maskKernel
  rw [xorCfg_flipAt]
  exact h x _ v

theorem isStationary_maskKernel_uniform {P : Config V → Config V → ℝ}
    (h : IsStationary P uniformLaw) (z : Config V) :
    IsStationary (maskKernel z P) uniformLaw where
  isLaw := h.isLaw
  invariant y := h.invariant (xorCfg z y)

/-- Masks preserve the systems of Theorem 1 with uniform stationary law. -/
theorem admissibleUniform_maskKernel {G : SimpleGraph V} {R : ℕ} {η : ℝ}
    {P : Config V → Config V → ℝ} {π : Config V → ℝ} (h : AdmissibleUniform G R η P π)
    (z : Config V) : AdmissibleUniform G R η (maskKernel z P) π where
  isLocal := isLocalKernel_maskKernel h.isLocal z
  pos x y := h.pos x _
  noise := noiseBound_maskKernel h.noise z
  stationary := by
    rw [h.uniform]; exact isStationary_maskKernel_uniform (h.uniform ▸ h.stationary) z
  uniform := h.uniform

/-! ## The risk (3) with local data -/

/-- **Eq. (3).** The minimax Rényi prediction risk of a class `C` of systems (kernel, stationary
law) on the sites `V`, for a learner receiving the local data `J_k`, per site. -/
def predRisk (α : ℝ≥0∞) (C : SystemClass V) (k : ℕ) : ℝ≥0∞ :=
  minimaxRisk α (Fintype.card V)
    (fun s : (Config V → Config V → ℝ) × (Config V → ℝ) => C s.1 s.2) (fun s => s.1)
    (fun s => localData k s.1 s.2)

theorem logb_card_config : Real.logb 2 (Fintype.card (Config V)) = Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **The translation lower bound with local data.** If all masks of a kernel `P` with `k`-fresh
outputs belong to the class (with a common stationary law `π`), then against every predictor
built from the local data some mask costs at least `n - H_α(P_x)` at the input `x`. -/
theorem exists_mask_ge {α : ℝ≥0∞} (hα : α ≠ 0) {k : ℕ} {P : Config V → Config V → ℝ}
    (hP : KFreshOutputs k P) (π : Config V → ℝ) (x : Config V) (hx : IsLaw (P x))
    (pred : LocalData V → Config V → Config V → ℝ) (hpred : ∀ d x, IsLaw (pred d x)) :
    ∃ z, ENNReal.ofReal (Fintype.card V - renyiEnt α (P x)) ≤
      renyiDiv α (maskKernel z P x) (pred (localData k (maskKernel z P) π) x) := by
  have := exists_ge_of_translates (S := (Config V → Config V → ℝ) × (Config V → ℝ)) hα
    (ker := fun s => s.1) (obs := fun s => localData k s.1 s.2)
    (fun z => (maskKernel z P, π)) (d := localData k P π)
    (fun z => localData_maskKernel hP z π) x hx (regularFamily_xor V)
    (fun z => maskKernel_apply_eq_comp z P x) pred hpred
  rwa [logb_card_config] at this

/-- **The translation lower bound for the risk (3) with local data.** -/
theorem le_predRisk_of_masks {α : ℝ≥0∞} (hα : α ≠ 0) {C : SystemClass V} {k : ℕ}
    {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hC : ∀ z, C (maskKernel z P) π)
    (hP : KFreshOutputs k P) (x : Config V) (hx : IsLaw (P x)) :
    ENNReal.ofReal (Fintype.card V - renyiEnt α (P x)) / Fintype.card V ≤ predRisk α C k := by
  have := le_minimaxRisk_of_translates (S := (Config V → Config V → ℝ) × (Config V → ℝ)) hα
    (Fintype.card V) (C := fun s => C s.1 s.2) (ker := fun s => s.1)
    (obs := fun s => localData k s.1 s.2) (fun z => (maskKernel z P, π)) hC
    (d := localData k P π) (fun z => localData_maskKernel hP z π) x hx (regularFamily_xor V)
    (fun z => maskKernel_apply_eq_comp z P x)
  rwa [logb_card_config] at this

end Masks

end Irrev.Cap
