import IrrevCapPredRisk
import IrrevMatrixNoise

/-! # The prediction lower bound (16)

`capacity.tex`, end of "A translation argument for every order":

> The entropy `H_α(q)` is at most `d + m H_α(p)`. It comes from the joint word of `d` fair bits
> and `m` flips by a deterministic map. Merging atoms cannot increase any of these entropies.
> Additivity on products gives `P_{α,R,k} ≥ (3m/n)(C_α - η)`. (16)

Here `q` is the matrix part's noise law `Irrev.Matrix.noiseLaw A (bernProd p)` of `A U ⊕ E`
(`U` uniform, `E` independent rate-`p` flips) on `m = |ι|` coordinates, and
`d = dim im A`.

## Main results
* `renyiEnt_noiseLaw_le`: `H_α(q) ≤ d + m H_α(p)` for every order `0 < α ≤ ∞`.
* `tripleLaw q Rst`: the output law of the construction at one input (three independent words of
  law `q` on the active groups and fair bits on the reset sites `Rst`), and
  `logb_card_sub_renyiEnt_tripleLaw`: `log N - H_α = 3 (m - H_α(q))`.
* `three_mul_le_gap`: `3 m (C_α - η) ≤ 3 (m - H_α(q))` when `d ≤ η m`.
* `predRisk_ge_eq16`: **eq. (16)** for the risk (3) with local data: if all masks of a kernel `P`
  with `k`-fresh outputs belong to the class, and at some input `P_x` is the law `tripleLaw q`
  read through an identification of configurations, then
  `(3m/n)(C_α - η) ≤ P_{α}(C, k)`.
* `minimaxRisk_ge_eq16`: the same for the abstract risk with any data invisible to masks (used for
  the movable sensors).
-/

noncomputable section

namespace Irrev.Cap

open Finset Predict Irrev.Matrix
open scoped ENNReal

/-! ## Flat laws -/

section Flat

variable {Ω : Type*} [Fintype Ω]

/-- A law whose atoms all have the same mass `c` has Rényi entropy `-log c` at every order. -/
theorem renyiEnt_of_flat {ρ : Ω → ℝ} (hρ : IsLaw ρ) {c : ℝ} (hc : 0 < c)
    (hflat : ∀ y, ρ y = 0 ∨ ρ y = c) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α ρ = -Real.logb 2 c := by
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · obtain ⟨y, hy⟩ := law_exists_pos hρ
    have hmax : maxAtom ρ = c := by
      rw [maxAtom]
      have hyc : ρ y = c := (hflat y).resolve_left hy.ne'
      rw [iSup_eq_of_forall_le (y := y), hyc]
      intro z
      rcases hflat z with h | h <;> rw [h, hyc]; exact hc.le
    rw [renyiEnt_top, hmax]
  · have e : ∀ y, ρ y * Real.logb 2 (ρ y) = ρ y * Real.logb 2 c := by
      intro y; rcases hflat y with h | h <;> rw [h]; simp
    rw [renyiEnt_one, shannon]
    simp only [e, ← sum_mul, hρ.sum_eq_one, one_mul]
  all_goals
    have ha0' : (0 : ℝ) < a := by linarith
    have e : ∀ y, ρ y ^ a = ρ y * c ^ (a - 1) := by
      intro y
      rcases hflat y with h | h
      · rw [h, Real.zero_rpow ha0'.ne', zero_mul]
      · rw [h, rpow_eq_mul_rpow_sub_one hc.le ha0'.ne']
    rw [renyiEnt_ofReal ha0' (by linarith), entSum]
    simp only [e, ← sum_mul, hρ.sum_eq_one, one_mul]
    rw [Real.logb_rpow_eq_mul_logb_of_pos hc]
    have : 1 - a ≠ 0 := by linarith
    field_simp
    ring

end Flat

/-! ## The entropy of the noise word -/

section Noise

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

theorem isLaw_of_isProb {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} (h : IsProb q) : IsLaw q :=
  ⟨h.1, h.2⟩

omit [DecidableEq ι] in
/-- Independent rate-`p` flips are the product of rate-`p` bits. -/
theorem bernProd_eq_piLaw (p : ℝ) : bernProd (ι := ι) p = piLaw fun _ => bitLaw p := rfl

/-- `H_α` of `m` independent flips is `m H_α(p)`. -/
theorem renyiEnt_bernProd {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α (bernProd (ι := ι) p) = Fintype.card ι * renyiEnt α (bitLaw p) := by
  rw [bernProd_eq_piLaw, renyiEnt_piLaw (fun _ => bitLaw_isLaw hp0 hp1) hα, sum_const,
    card_univ, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem bernProd_zero_apply (e : ι → ZMod 2) : bernProd (ι := ι) 0 e = if e = 0 then 1 else 0 := by
  unfold bernProd
  have h : ∀ i, (if e i = 1 then (0 : ℝ) else 1 - 0) = if e i = 0 then 1 else 0 := by
    intro i
    have : e i = 0 ∨ e i = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (e i)
    rcases this with h | h <;> simp [h]
  simp only [h]
  rw [prod_boole]
  congr 1
  apply propext
  simp [funext_iff]

/-- The noise word `A U ⊕ E` is the image of the independent pair `(A U, E)` under addition. -/
theorem noiseLaw_eq_pushLaw (A : Matrix ι β (ZMod 2)) (w : (ι → ZMod 2) → ℝ) :
    noiseLaw A w = pushLaw (fun z : (ι → ZMod 2) × (ι → ZMod 2) => z.1 + z.2)
      (pairLaw (noiseLaw A (bernProd 0)) w) := by
  funext z
  unfold pushLaw pairLaw
  rw [sum_filter, Fintype.sum_prod_type]
  have inner : ∀ x : ι → ZMod 2,
      (∑ e : ι → ZMod 2, if x + e = z then noiseLaw A (bernProd 0) x * w e else 0) =
        noiseLaw A (bernProd 0) x * w (z - x) := by
    intro x
    rw [sum_eq_single (z - x)]
    · simp
    · intro e _ he
      have : x + e ≠ z := fun h => he (by rw [← h]; abel)
      simp [this]
    · simp
  simp only [inner]
  unfold noiseLaw
  simp only [bernProd_zero_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_eq_single (A.mulVec U)]
  · simp
  · intro x _ hx
    simp [sub_ne_zero.2 hx]
  · simp

/-- `H_α` of the uniform word `A U` on `W = im A` is `d = dim W`. -/
theorem renyiEnt_noiseLaw_zero (A : Matrix ι β (ZMod 2)) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α (noiseLaw A (bernProd 0)) =
      Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := by
  classical
  set d := Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin)
  have hc : (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹ := by positivity
  rw [renyiEnt_of_flat (isLaw_of_isProb (noiseLaw_isProb A (bernProd_isProb le_rfl zero_le_one)))
    hc _ hα]
  · rw [Real.logb_inv, neg_neg, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  · intro y
    rw [noiseLaw_zero_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- **`H_α(q) ≤ d + m H_α(p)`** for the noise word `q` of law `A U ⊕ E`, at every order. -/
theorem renyiEnt_noiseLaw_le (A : Matrix ι β (ZMod 2)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α (noiseLaw A (bernProd p)) ≤
      Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) +
        Fintype.card ι * renyiEnt α (bitLaw p) := by
  rw [noiseLaw_eq_pushLaw]
  have h0 := isLaw_of_isProb (noiseLaw_isProb A (bernProd_isProb (ι := ι) le_rfl zero_le_one))
  have hw := isLaw_of_isProb (bernProd_isProb (ι := ι) hp0 hp1)
  refine (renyiEnt_pushLaw_le (pairLaw_isLaw h0 hw) _ hα).trans_eq ?_
  rw [renyiEnt_pairLaw h0 hw hα, renyiEnt_noiseLaw_zero A hα, renyiEnt_bernProd hp0 hp1 hα]

end Noise

/-! ## The output law of the construction -/

section Triple

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Rst : Type*) [Fintype Rst] [DecidableEq Rst]

/-- The output law of the construction at one input: independent words of law `q` on the three
active groups and fair bits on the reset sites `Rst` ("three independent `q` words and fair
remaining coordinates"). -/
def tripleLaw (q : (ι → ZMod 2) → ℝ) : (Fin 3 → ι → ZMod 2) × (Rst → ZMod 2) → ℝ :=
  pairLaw (piLaw fun _ : Fin 3 => q) (unifLaw (Rst → ZMod 2))

variable {Rst}

theorem tripleLaw_isLaw {q : (ι → ZMod 2) → ℝ} (hq : IsLaw q) : IsLaw (tripleLaw Rst q) :=
  pairLaw_isLaw (piLaw_isLaw fun _ => hq) unifLaw_isLaw

theorem renyiEnt_tripleLaw {q : (ι → ZMod 2) → ℝ} (hq : IsLaw q) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α (tripleLaw Rst q) = 3 * renyiEnt α q + Fintype.card Rst := by
  rw [tripleLaw, renyiEnt_pairLaw (piLaw_isLaw fun _ => hq) unifLaw_isLaw hα,
    renyiEnt_piLaw (fun _ => hq) hα, renyiEnt_unifLaw hα]
  simp [ZMod.card, Real.logb_pow, Real.logb_self_eq_one]

theorem logb_card_triple :
    Real.logb 2 (Fintype.card ((Fin 3 → ι → ZMod 2) × (Rst → ZMod 2))) =
      3 * Fintype.card ι + Fintype.card Rst := by
  simp [Fintype.card_prod, ZMod.card, Real.logb_mul, Real.logb_pow,
    Real.logb_self_eq_one, ← pow_mul]
  ring

/-- `log N - H_α(output) = 3 (m - H_α(q))`: the reset sites cancel. -/
theorem logb_card_sub_renyiEnt_tripleLaw {q : (ι → ZMod 2) → ℝ} (hq : IsLaw q) {α : ℝ≥0∞}
    (hα : α ≠ 0) :
    Real.logb 2 (Fintype.card ((Fin 3 → ι → ZMod 2) × (Rst → ZMod 2))) -
        renyiEnt α (tripleLaw Rst q) = 3 * (Fintype.card ι - renyiEnt α q) := by
  rw [logb_card_triple, renyiEnt_tripleLaw hq hα]; ring

/-- The arithmetic of (16): `3 m (C_α - η) ≤ 3 (m - H_α(q))` for `q` the noise word with
`d = dim W ≤ η m`. -/
theorem three_mul_le_gap {β : Type*} [Fintype β] [DecidableEq β] (A : Matrix ι β (ZMod 2))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {α : ℝ≥0∞} (hα : α ≠ 0) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    3 * Fintype.card ι * (capAlpha α p - η) ≤
      3 * (Fintype.card ι - renyiEnt α (noiseLaw A (bernProd p))) := by
  have h := renyiEnt_noiseLaw_le A hp0 hp1 hα
  rw [capAlpha]
  nlinarith

end Triple

/-! ## Eq. (16) -/

section Eq16

variable {ι β Rst : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype Rst]
  [DecidableEq Rst]

/-- **Eq. (16), abstract risk.** Systems `s z` indexed by a regular family of relabellings of the
output space `Ω`, all giving the learner the same data, whose output laws at one input are the
translates of `tripleLaw q ∘ e` for the noise word `q` of `A U ⊕ E` and an identification
`e : Ω ≃ (Fin 3 → ι → ZMod 2) × (Rst → ZMod 2)`. If `d ≤ η m` then the risk is at least
`(3m/n)(C_α - η)`. -/
theorem minimaxRisk_ge_eq16 {S X Ω D I : Type*} [Fintype Ω] [Fintype I] {α : ℝ≥0∞} (hα : α ≠ 0)
    {n : ℕ} (hn : 0 < n) {C : S → Prop} {ker : S → X → Ω → ℝ} {obs : S → D} (s : I → S)
    (hC : ∀ i, C (s i)) {d : D} (hobs : ∀ i, obs (s i) = d) (x : X) {σ : I → Ω → Ω}
    (hσ : RegularFamily σ) (e : Ω ≃ (Fin 3 → ι → ZMod 2) × (Rst → ZMod 2))
    (A : Matrix ι β (ZMod 2)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hker : ∀ i, ker (s i) x = tripleLaw Rst (noiseLaw A (bernProd p)) ∘ e ∘ σ i) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / n * (capAlpha α p - η)) ≤
      minimaxRisk α n C ker obs := by
  have hq := isLaw_of_isProb (noiseLaw_isProb A (bernProd_isProb (ι := ι) hp0 hp1))
  have hμ : IsLaw (tripleLaw Rst (noiseLaw A (bernProd p)) ∘ e) :=
    ⟨fun y => (tripleLaw_isLaw hq).nonneg _,
      by rw [← (tripleLaw_isLaw (Rst := Rst) hq).sum_eq_one]; exact e.sum_comp _⟩
  have h := le_minimaxRisk_of_translates hα n s hC hobs x hμ hσ hker
  refine le_trans ?_ h
  rw [renyiEnt_comp_equiv, Fintype.card_congr e, logb_card_sub_renyiEnt_tripleLaw hq hα]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [show 3 * (Fintype.card ι : ℝ) / n * (capAlpha α p - η) =
      3 * Fintype.card ι * (capAlpha α p - η) / n by ring,
    ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (three_mul_le_gap A hp0 hp1 hα hd)) _

/-- **Eq. (16)** for the risk (3) with local data: `(3m/n)(C_α - η) ≤ P_α(C, k)`, whenever
all masks of a kernel `P` with `k`-fresh outputs are in the class `C` (with a common stationary
law) and the output law at one input `x` is `tripleLaw q` read through an identification `e` of
configurations, `q` the noise word of `A U ⊕ E` with `d = dim im A ≤ η m`. -/
theorem predRisk_ge_eq16 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {α : ℝ≥0∞}
    (hα : α ≠ 0) {C : SystemClass V} {k : ℕ} {P : Config V → Config V → ℝ}
    {π : Config V → ℝ} (hC : ∀ z, C (maskKernel z P) π) (hP : KFreshOutputs k P)
    (x : Config V) (e : Config V ≃ (Fin 3 → ι → ZMod 2) × (Rst → ZMod 2))
    (A : Matrix ι β (ZMod 2)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : P x = tripleLaw Rst (noiseLaw A (bernProd p)) ∘ e) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * Fintype.card ι) :
    ENNReal.ofReal (3 * Fintype.card ι / Fintype.card V * (capAlpha α p - η)) ≤
      predRisk α C k := by
  refine minimaxRisk_ge_eq16 hα Fintype.card_pos (fun z => (maskKernel z P, π)) hC
    (d := localData k P π) (fun z => localData_maskKernel hP z π) x (regularFamily_xor V) e A hp0
    hp1 (fun z => ?_) hd
  show maskKernel z P x = _
  rw [maskKernel_apply_eq_comp, hx]
  rfl

end Eq16

end Irrev.Cap
