import IrrevBridgeLocalGraph
import IrrevBridgeConverseFano

/-! # A weak (Fano) converse for the hidden storage rate

Sections "One deadline and the exact cost curve", "Several messages with different lifetimes" and
"Converse for all deadlines" of `bridge.tex`, with Fano's inequality in place of the paper's
conditioning on joint success (so a weak converse: the error `ε` enters as the factor `1 - ε`).

Setting: the dynamics (dyn) with `uP = u` and `k`-wise privacy (privacy), `p ≠ 1/2`, the removal
partition `(c, S)` of the capacity part at threshold `a` with parts of at most `k` sites and
`N = |J₀| = #(missing G R c S)`; a message `M` uniform on `β` (`m = log₂ |β|` bits), prepared laws
`ν a` of `X₀`, and a decoder `dec` reading `X_T` with average error `ε`.

* `weak_converse`: `m(1 - ε) - 1 ≤ F_{N,T}(B)` for every `B ≥ B_avg`, in particular `B = B_avg`
  (eq. (average)) and `B = B_peak` (eq. (peak), `avgBudget_le_peakBudget`).
* `weak_converse_per_site`: divided by `n`, with homogeneity and eq. (peeling):
  `(m(1 - ε) - 1)/n ≤ F_{s_{a,k}(G) + 2 v_R a, T}(B/n)`.
* `weak_converse_sat`, `weak_converse_sat_per_site`: the unbudgeted saturated form
  `m(1 - ε) - 1 ≤ N [1 - h(p_T)] ≤ (s_{a,k}(G) + 2 v_R a) n [1 - h(p_T)]`, from the saturation
  property of the curve.
* `weak_converse_unbudgeted`: with no curve interface at all (the saturated curve `satCurve` at
  `t = 1` and data processing), `m(1 - ε) - 1 ≤ N [1 - h(p)]` for every `T ≥ 1`.
* `recur_link`: one link of the multi-deadline recursion (recur) in weak form: for messages
  `(M_i, M_{>i})`, `M_i` uniform and independent of `M_{>i}`,
  `m_i(1 - ε_i) - 1 + 𝖣(X_{T_i} | M_{>i}) ≤ F_{N,Δ_i}(𝖣(X_{T_{i-1}} | M_i, M_{>i}))`.
* `converse_hyps_satisfiable`, `converse_sat_hyps_satisfiable`: every hypothesis bundle above is
  satisfiable (fair coins, the curves `minCurve`/`constCurve`, the removal partition).
-/

noncomputable section

namespace Irrev.Bridge.Local

open Finset Real Irrev Irrev.Positive Irrev.Cap.Upper

universe u v

variable {V : Type v} [Fintype V] [DecidableEq V]

section Converse

variable {G : SimpleGraph V} [DecidableRel G.Adj] {R k : ℕ}

omit [DecidableRel G.Adj] in
theorem flipSystem_stoch {p : ℝ} {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) :
    (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1) ∧ (∀ y, ∑ x, P x y = 1) := by
  obtain ⟨T', hp0, hp1, hker, hst⟩ := hsys
  subst hker
  refine ⟨(flipDyn T' p hp0 hp1).kernel_nonneg, (flipDyn T' p hp0 hp1).sum_kernel, fun y => ?_⟩
  have h := hst.invariant y
  have hn : ((2 : ℝ) ^ Fintype.card V)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  simp only [uniformLaw, ← mul_sum] at h
  exact (mul_right_inj' hn).1 (h.trans (mul_one _).symm)

variable {β : Type u} [Fintype β] [DecidableEq β] [Nonempty β]

/-- **Weak converse, one deadline.** `m(1 - ε) - 1 ≤ F_{N,T}(B)` for every `B ≥ B_avg`. -/
theorem weak_converse {p : ℝ} (hp : p ≠ 1 / 2) {F : ℝ → ℕ → ℝ → ℝ}
    (hF : GerberBound.{max u v, v} p F) (hmono : CurveMono F) (hsemi : CurveSemigroup F)
    {P : Config V → Config V → ℝ} (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Private k P)
    {a : ℝ} {c : V → V} {S : Finset V} (hrem : IsRemoval G a k c S)
    {ν : β → Config V → ℝ} (hν : IsPrep ν) {B : ℝ} (hB : avgBudget ν ≤ B)
    (dec : Config V → β) {T : ℕ} (hT : 1 ≤ T) :
    logb 2 (Fintype.card β) * (1 - errProb dec ((pushKernel P)^[T] (prepLaw ν))) - 1 ≤
      F #(missing G R c S) T B := by
  obtain ⟨hP, hP1, -⟩ := flipSystem_stoch hsys
  have h0 := isJointLaw_prepLaw hν
  have hTlaw := isJointLaw_iterate hP hP1 h0 T
  have hrow : ∀ b, ∑ x, (pushKernel P)^[T] (prepLaw ν) b x = (Fintype.card β : ℝ)⁻¹ :=
    fun b => (sum_iterate_pushKernel hP1 _ T b).trans (sum_prepLaw hν b)
  have h1 := deficit_fano hTlaw hrow dec
  have h2 := deficit_iterate_le_curve hp hF hmono hsemi hsys hpriv hrem h0 hT
  rw [← avgBudget_eq hν] at h2
  have hB0 := avgBudget_nonneg hν
  have h3 := hmono (#(missing G R c S) : ℝ) T (Nat.cast_nonneg _) hB0 (hB0.trans hB) hB
  linarith

/-- **Weak converse per site.** With eq. (peeling) and the homogeneity of the curve:
`(m(1 - ε) - 1)/n ≤ F_{s_{a,k}(G) + 2 v_R a, T}(B/n)` for every `B ≥ B_avg`. -/
theorem weak_converse_per_site [Nonempty V] {p : ℝ} (hp : p ≠ 1 / 2) {F : ℝ → ℕ → ℝ → ℝ}
    (hF : GerberBound.{max u v, v} p F) (hmono : CurveMono F) (hsemi : CurveSemigroup F)
    (hhom : CurveHomog F) (hsize : CurveMonoSize F)
    {P : Config V → Config V → ℝ} (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Private k P)
    {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) {c : V → V} {S : Finset V}
    (hrem : IsRemoval G a k c S) {ν : β → Config V → ℝ} (hν : IsPrep ν) {B : ℝ}
    (hB : avgBudget ν ≤ B) (dec : Config V → β) {T : ℕ} (hT : 1 ≤ T) :
    (logb 2 (Fintype.card β) * (1 - errProb dec ((pushKernel P)^[T] (prepLaw ν))) - 1) /
        Fintype.card V ≤
      F (sFrac G a k + 2 * (D + 1) ^ R * a) T (B / Fintype.card V) := by
  have h := weak_converse hp hF hmono hsemi hsys hpriv hrem hν hB dec hT
  set s' := sFrac G a k + 2 * (D + 1) ^ R * a
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hs' : 0 ≤ s' := add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by positivity)
  have hB0 : 0 ≤ B := (avgBudget_nonneg hν).trans hB
  have hN := card_missing_le' (R := R) hD ha hrem
  have h1 := hsize T B _ (s' * Fintype.card V) (Nat.cast_nonneg _) hN hB0
  have h2 := hhom (Fintype.card V) s' T (B / Fintype.card V) hn hs' (div_nonneg hB0 hn.le)
  rw [mul_div_cancel₀ _ hn.ne', mul_comm] at h2
  rw [div_le_iff₀ hn, mul_comm]
  linarith

/-- **Weak converse, saturated form.** If the curve saturates at `s [1 - h(p_t)]`, then
`m(1 - ε) - 1 ≤ N [1 - h(p_T)]`, whatever the budget. -/
theorem weak_converse_sat {p : ℝ} (hp : p ≠ 1 / 2) {F : ℝ → ℕ → ℝ → ℝ}
    (hF : GerberBound.{max u v, v} p F) (hmono : CurveMono F) (hsemi : CurveSemigroup F)
    (hsat : CurveSaturation p F)
    {P : Config V → Config V → ℝ} (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Private k P)
    {a : ℝ} {c : V → V} {S : Finset V} (hrem : IsRemoval G a k c S)
    {ν : β → Config V → ℝ} (hν : IsPrep ν) (dec : Config V → β) {T : ℕ} (hT : 1 ≤ T) :
    logb 2 (Fintype.card β) * (1 - errProb dec ((pushKernel P)^[T] (prepLaw ν))) - 1 ≤
      #(missing G R c S) * (1 - binEntBits (pT p T)) := by
  have h := weak_converse hp hF hmono hsemi hsys hpriv hrem hν le_rfl dec hT
  exact h.trans (hsat _ T _ (Nat.cast_nonneg _) (avgBudget_nonneg hν) (Nat.one_le_cast.2 hT))

/-- The saturated weak converse with eq. (peeling):
`m(1 - ε) - 1 ≤ (s_{a,k}(G) + 2 v_R a) n [1 - h(p_T)]`. -/
theorem weak_converse_sat_per_site {p : ℝ} (hp : p ≠ 1 / 2) {F : ℝ → ℕ → ℝ → ℝ}
    (hF : GerberBound.{max u v, v} p F) (hmono : CurveMono F) (hsemi : CurveSemigroup F)
    (hsat : CurveSaturation p F)
    {P : Config V → Config V → ℝ} (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Private k P)
    {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) {c : V → V} {S : Finset V}
    (hrem : IsRemoval G a k c S) {ν : β → Config V → ℝ} (hν : IsPrep ν) (dec : Config V → β)
    {T : ℕ} (hT : 1 ≤ T) :
    logb 2 (Fintype.card β) * (1 - errProb dec ((pushKernel P)^[T] (prepLaw ν))) - 1 ≤
      (sFrac G a k + 2 * (D + 1) ^ R * a) * Fintype.card V * (1 - binEntBits (pT p T)) := by
  have h := weak_converse_sat hp hF hmono hsemi hsat hsys hpriv hrem hν dec hT
  have hN := card_missing_le' (R := R) hD ha hrem
  have h1 : 0 ≤ 1 - binEntBits (pT p T) := sub_nonneg.2 (binEntBits_le_one _)
  exact h.trans (mul_le_mul_of_nonneg_right hN h1)

/-- Data processing: a doubly stochastic step does not increase the deficit. -/
theorem deficit_pushKernel_le {U : Type*} [Fintype U] {P : Config V → Config V → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1) (hcol : ∀ y, ∑ x, P x y = 1)
    {φ : U → Config V → ℝ} (hφ : ∀ b x, 0 ≤ φ b x) :
    deficit (pushKernel P φ) ≤ deficit φ := by
  have := condEnt_le_push hφ P hP hP1 hcol
  unfold deficit
  linarith

/-- **Weak converse without any curve interface**: `m(1 - ε) - 1 ≤ N [1 - h(p)]` for every
`T ≥ 1` (one step of the saturated curve, then data processing). -/
theorem weak_converse_unbudgeted {p : ℝ} (hp : p ≠ 1 / 2) {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Private k P)
    {a : ℝ} {c : V → V} {S : Finset V} (hrem : IsRemoval G a k c S)
    {ν : β → Config V → ℝ} (hν : IsPrep ν) (dec : Config V → β) {T : ℕ} (hT : 1 ≤ T) :
    logb 2 (Fintype.card β) * (1 - errProb dec ((pushKernel P)^[T] (prepLaw ν))) - 1 ≤
      #(missing G R c S) * (1 - binEntBits p) := by
  obtain ⟨hP, hP1, hcol⟩ := flipSystem_stoch hsys
  obtain ⟨_, hp0, hp1, -, -⟩ := id hsys
  have h0 := isJointLaw_prepLaw hν
  have hTlaw := isJointLaw_iterate hP hP1 h0 T
  have hrow : ∀ b, ∑ x, (pushKernel P)^[T] (prepLaw ν) b x = (Fintype.card β : ℝ)⁻¹ :=
    fun b => (sum_iterate_pushKernel hP1 _ T b).trans (sum_prepLaw hν b)
  have h1 := deficit_fano hTlaw hrow dec
  have hstep := lemma3 hp (gerberBound_satCurve.{max u v, v} hp0 hp1) (curveMono_satCurve p)
    hsys hpriv hrem (prepLaw ν) h0
  simp only [satCurve, pT_one] at hstep
  have hmon : ∀ j, deficit ((pushKernel P)^[j] (pushKernel P (prepLaw ν))) ≤
      deficit (pushKernel P (prepLaw ν)) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (deficit_pushKernel_le hP hP1 hcol
        (isJointLaw_iterate hP hP1 (isJointLaw_pushKernel h0 hP hP1) j).nonneg).trans ih
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [Function.iterate_succ_apply] at h1 ⊢
  linarith [hmon j]

/-- **One link of the recursion (recur), weak form.** Let `ψ` be the law of
`((M_i, M_{>i}), X_{T_{i-1}})` with `M_i` uniform on `β₁` and independent of `M_{>i}`, and let
`dec` decode `M_i` from `X_{T_i}`, `T_i = T_{i-1} + Δ`, with average error `ε_i`. Then
`m_i(1 - ε_i) - 1 + 𝖣(X_{T_i} | M_{>i}) ≤ F_{N,Δ}(𝖣(X_{T_{i-1}} | M_i, M_{>i}))`. -/
theorem recur_link {p : ℝ} (hp : p ≠ 1 / 2) {F : ℝ → ℕ → ℝ → ℝ}
    (hF : GerberBound.{max u v, v} p F) (hmono : CurveMono F) (hsemi : CurveSemigroup F)
    {P : Config V → Config V → ℝ} (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Private k P)
    {a : ℝ} {c : V → V} {S : Finset V} (hrem : IsRemoval G a k c S)
    {β₁ β₂ : Type u} [Fintype β₁] [DecidableEq β₁] [Fintype β₂]
    {ψ : β₁ × β₂ → Config V → ℝ} (hψ : IsJointLaw ψ)
    (hunif : ∀ b₁ b₂, ∑ x, ψ (b₁, b₂) x = (Fintype.card β₁ : ℝ)⁻¹ * ∑ b₁', ∑ x, ψ (b₁', b₂) x)
    (dec : Config V → β₁) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    logb 2 (Fintype.card β₁) * (1 - errProb dec (marg₁ ((pushKernel P)^[Δ] ψ))) - 1 +
        deficit (marg₂ ((pushKernel P)^[Δ] ψ)) ≤
      F #(missing G R c S) Δ (deficit ψ) := by
  obtain ⟨hP, hP1, -⟩ := flipSystem_stoch hsys
  have hΔlaw := isJointLaw_iterate hP hP1 hψ Δ
  have hunif' : ∀ b₁ b₂, ∑ x, (pushKernel P)^[Δ] ψ (b₁, b₂) x =
      (Fintype.card β₁ : ℝ)⁻¹ * ∑ b₁', ∑ x, (pushKernel P)^[Δ] ψ (b₁', b₂) x := by
    intro b₁ b₂
    simp only [sum_iterate_pushKernel hP1]
    exact hunif b₁ b₂
  have h1 := deficit_fano_gain hΔlaw hunif' dec
  have h2 := deficit_iterate_le_curve hp hF hmono hsemi hsys hpriv hrem hψ hΔ
  linarith

omit [DecidableEq β] [Nonempty β] in
theorem sum_prepLaw_marg₂ {β₁ β₂ : Type*} [Fintype β₁] [Nonempty β₁] [Fintype β₂]
    {ν : β₁ × β₂ → Config V → ℝ} (hν : IsPrep ν) {K : Config V → Config V → ℝ}
    (hK1 : ∀ x, ∑ y, K x y = 1) (T : ℕ) (b₂ : β₂) :
    ∑ x, marg₂ ((pushKernel K)^[T] (prepLaw ν)) b₂ x = (Fintype.card β₂ : ℝ)⁻¹ := by
  unfold marg₂
  rw [sum_comm]
  simp_rw [sum_iterate_pushKernel hK1, sum_prepLaw hν, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

/-- **Weak converse for two deadlines** (the recursion (recur) for `L = 2`, weak form). Words
`M₁ ∈ β₁`, `M₂ ∈ β₂`, independent and uniform, prepared jointly by `ν`; `M₁` is decoded from
`X_{T₁}` with average error `ε₁` and `M₂` from `X_{T₂}`, `T₂ = T₁ + Δ₂`, with error `ε₂`.
With `r_i = m_i(1 - ε_i) - 1`: `c₁ = F_{N,T₁}(B) - r₁ ≥ 0` and `r₂ ≤ F_{N,Δ₂}(c₁)`, for every
`B ≥ B_avg`. -/
theorem weak_converse_two {p : ℝ} (hp : p ≠ 1 / 2) {F : ℝ → ℕ → ℝ → ℝ}
    (hF : GerberBound.{max u v, v} p F) (hmono : CurveMono F) (hsemi : CurveSemigroup F)
    {P : Config V → Config V → ℝ} (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Private k P)
    {a : ℝ} {c : V → V} {S : Finset V} (hrem : IsRemoval G a k c S)
    {β₁ β₂ : Type u} [Fintype β₁] [DecidableEq β₁] [Nonempty β₁] [Fintype β₂] [DecidableEq β₂]
    [Nonempty β₂] {ν : β₁ × β₂ → Config V → ℝ} (hν : IsPrep ν) {B : ℝ} (hB : avgBudget ν ≤ B)
    (dec₁ : Config V → β₁) (dec₂ : Config V → β₂) {T₁ Δ₂ : ℕ} (hT₁ : 1 ≤ T₁) (hΔ₂ : 1 ≤ Δ₂) :
    0 ≤ F #(missing G R c S) T₁ B - (logb 2 (Fintype.card β₁) *
        (1 - errProb dec₁ (marg₁ ((pushKernel P)^[T₁] (prepLaw ν)))) - 1) ∧
      logb 2 (Fintype.card β₂) *
          (1 - errProb dec₂ (marg₂ ((pushKernel P)^[Δ₂] ((pushKernel P)^[T₁] (prepLaw ν))))) - 1
        ≤ F #(missing G R c S) Δ₂ (F #(missing G R c S) T₁ B - (logb 2 (Fintype.card β₁) *
          (1 - errProb dec₁ (marg₁ ((pushKernel P)^[T₁] (prepLaw ν)))) - 1)) := by
  obtain ⟨hP, hP1, -⟩ := flipSystem_stoch hsys
  have hψ := isJointLaw_prepLaw hν
  have hunif : ∀ b₁ b₂, ∑ x, prepLaw ν (b₁, b₂) x =
      (Fintype.card β₁ : ℝ)⁻¹ * ∑ b₁', ∑ x, prepLaw ν (b₁', b₂) x := by
    intro b₁ b₂
    simp_rw [sum_prepLaw hν, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
  have L1 := recur_link hp hF hmono hsemi hsys hpriv hrem hψ hunif dec₁ hT₁
  rw [← avgBudget_eq hν] at L1
  set φ₁ := (pushKernel P)^[T₁] (prepLaw ν)
  set r₁ := logb 2 (Fintype.card β₁) * (1 - errProb dec₁ (marg₁ φ₁)) - 1
  have hφ' : IsJointLaw (marg₂ φ₁) := isJointLaw_marg₂ (isJointLaw_iterate hP hP1 hψ T₁)
  have hD1 := deficit_nonneg hφ'
  have hB0 := avgBudget_nonneg hν
  have hmB := hmono (#(missing G R c S) : ℝ) T₁ (Nat.cast_nonneg _) hB0 (hB0.trans hB) hB
  refine ⟨by linarith, ?_⟩
  have hrow : ∀ b₂, ∑ x, (pushKernel P)^[Δ₂] (marg₂ φ₁) b₂ x = (Fintype.card β₂ : ℝ)⁻¹ :=
    fun b₂ => (sum_iterate_pushKernel hP1 _ Δ₂ b₂).trans (sum_prepLaw_marg₂ hν hP1 T₁ b₂)
  have h2 := deficit_fano (isJointLaw_iterate hP hP1 hφ' Δ₂) hrow dec₂
  have h3 := deficit_iterate_le_curve hp hF hmono hsemi hsys hpriv hrem hφ' hΔ₂
  have h4 := hmono (#(missing G R c S) : ℝ) Δ₂ (Nat.cast_nonneg _) hD1 (Set.mem_Ici.2 (by linarith))
    (by linarith : deficit (marg₂ φ₁) ≤ F #(missing G R c S) T₁ B - r₁)
  rw [marg₂_iterate]
  linarith

end Converse

/-! ## Non-vacuity -/

section NonVacuity

/-- Fair coins are `k`-wise private for every `k`. -/
theorem private_coin (k : ℕ) : Private k (coinKernel (V := V)) := by
  intro x C _ y
  classical
  unfold cylMass coinKernel
  have h := sum_agree_one C y
  have e : ∀ y', (if Agree C y' y then ((2 : ℝ) ^ Fintype.card V)⁻¹ else 0) =
      ((2 : ℝ) ^ Fintype.card V)⁻¹ * (if Agree C y y' then 1 else 0) := by
    intro y'
    by_cases hy : Agree C y' y
    · simp [hy, hy.symm]
    · have : ¬ Agree C y y' := fun h => hy h.symm
      simp [hy, this]
  rw [sum_congr rfl fun y' _ => e y', ← mul_sum, h]
  have hpow : (2 : ℝ) ^ Fintype.card V = 2 ^ #Cᶜ * 2 ^ #C := by
    rw [← pow_add, card_compl, Nat.sub_add_cancel (card_le_univ C)]
  rw [hpow]
  field_simp

theorem isPrep_uniform (β : Type*) [Fintype β] :
    IsPrep (fun (_ : β) => (uniformLaw : Config V → ℝ)) where
  nonneg _ _ := inv_nonneg.2 (by positivity)
  sum_eq_one _ := by
    unfold uniformLaw
    rw [sum_const, card_univ, nsmul_eq_mul, card_config]
    exact mul_inv_cancel₀ (by positivity)

/-- The hypotheses of `weak_converse`, `weak_converse_per_site` and `recur_link` are jointly
satisfiable on every graph, for every `R`, `k ≥ 1` and `a` (fair coins at `p = 1/4`, the curve
`F_{s,t}(z) = min{z, s}`, the removal partition, uniform preparation). -/
theorem converse_hyps_satisfiable (G : SimpleGraph V) [DecidableRel G.Adj] (R : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (a : ℝ) (β : Type u) [Fintype β] :
    ∃ (c : V → V) (S : Finset V), IsRemoval G a k c S ∧ (1 / 4 : ℝ) ≠ 1 / 2 ∧
      GerberBound.{max u v, v} (1 / 4) minCurve ∧ CurveMono minCurve ∧
      CurveSemigroup minCurve ∧ CurveHomog minCurve ∧ CurveMonoSize minCurve ∧
      IsFlipSystem G R (1 / 4) coinKernel uniformLaw ∧ Private k (coinKernel (V := V)) ∧
      IsPrep (fun (_ : β) => (uniformLaw : Config V → ℝ)) := by
  obtain ⟨c, S, hrem⟩ := exists_removal (G := G) a hk
  exact ⟨c, S, hrem, by norm_num, gerberBound_minCurve (by norm_num) (by norm_num),
    curveMono_minCurve, curveSemigroup_minCurve, curveHomog_minCurve, curveMonoSize_minCurve,
    isFlipSystem_coin G R (by norm_num) (by norm_num), private_coin k, isPrep_uniform β⟩

/-- The hypotheses of `weak_converse_sat` (with saturation) are jointly satisfiable: at `p = 0`
the curve `F_{s,t}(z) = s` saturates at `s [1 - h(p_t)] = s`. -/
theorem converse_sat_hyps_satisfiable (G : SimpleGraph V) [DecidableRel G.Adj] (R : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (a : ℝ) :
    ∃ (c : V → V) (S : Finset V), IsRemoval G a k c S ∧ (0 : ℝ) ≠ 1 / 2 ∧
      GerberBound.{max u v, v} 0 constCurve ∧ CurveMono constCurve ∧
      CurveSemigroup constCurve ∧ CurveSaturation 0 constCurve ∧
      IsFlipSystem G R 0 coinKernel uniformLaw ∧ Private k (coinKernel (V := V)) := by
  obtain ⟨c, S, hrem⟩ := exists_removal (G := G) a hk
  refine ⟨c, S, hrem, by norm_num, gerberBound_constCurve le_rfl zero_le_one,
    curveMono_constCurve, curveSemigroup_constCurve, ?_,
    isFlipSystem_coin G R le_rfl zero_le_one, private_coin k⟩
  intro s t z _ _ _
  simp [constCurve, pT, binEntBits]

end NonVacuity

end Irrev.Bridge.Local
