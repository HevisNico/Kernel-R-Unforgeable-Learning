import IrrevBridgeLocalGerber

/-! # Messages, budgets, Fano's inequality and eq. (mixcost)

Sections "Dynamics, messages and preparation" and "Conditioning on a successful run" of
`bridge.tex`, the information-theoretic half of the weak converse.

* A message `M` uniform on a finite set `β` (`|β| = 2^m`, so `m = log₂ |β|`), prepared laws
  `ν a` of `X₀` (`IsPrep ν`); `prepLaw ν` is the joint law of `(M, X₀)`.
* `avgBudget ν = E_a D(ν_a ‖ u)` and `peakBudget ν = log max_{a,x} 2^n ν_a(x)`, eqs. (average)
  and (peak); `avgBudget_eq`: `B_avg = n - H(X₀ | M)`; `avgBudget_le_peakBudget`.
* `errProb dec φ`: the average error `Pr[dec(X) ≠ M]` of a decoder.
* `condEnt_fano_gain`, `deficit_fano_gain`: for `M₁` uniform and independent of `M₂`, decoded
  from `X` with average error `ε`, `𝖣(X | M₂) + m₁(1 - ε) - 1 ≤ 𝖣(X | M₁, M₂)` (Fano's
  inequality and the chain rule; this is the first line of the paper's converse display, with
  the Fano term in place of the conditioned-law term).
* `deficit_fano`: the case without `M₂`, `m(1 - ε) - 1 ≤ 𝖣(X | M)`.
* `mixcost`: **eq. (mixcost)**, `τ 𝖣̂(X₀ | M) ≤ 𝖣(X₀ | M) + h(τ)` for the law conditioned on an
  event of probability `τ > 0`; with `avgBudget_eq` this is `τ 𝖣̂(X₀ | M) ≤ B_avg + h(τ)`.
-/

noncomputable section

namespace Irrev.Bridge.Local

open Finset Real Irrev Irrev.Cap.Upper

/-! ## Marginals and row sums -/

section Marg

variable {β₁ β₂ α γ : Type*} [Fintype β₁] [Fintype β₂] [Fintype α] [Fintype γ]

/-- The law of `(M₁, X)` from the law of `((M₁, M₂), X)`. -/
def marg₁ (ψ : β₁ × β₂ → α → ℝ) (b₁ : β₁) (x : α) : ℝ := ∑ b₂, ψ (b₁, b₂) x

/-- The law of `(M₂, X)` from the law of `((M₁, M₂), X)`. -/
def marg₂ (ψ : β₁ × β₂ → α → ℝ) (b₂ : β₂) (x : α) : ℝ := ∑ b₁, ψ (b₁, b₂) x

/-- A stochastic kernel acting on the target preserves the law of the side variable. -/
theorem sum_pushKernel {β : Type*} {K : α → γ → ℝ} (hrow : ∀ a, ∑ c, K a c = 1)
    (φ : β → α → ℝ) (b : β) : ∑ c, pushKernel K φ b c = ∑ a, φ b a := by
  unfold pushKernel
  rw [sum_comm]
  simp_rw [← mul_sum, hrow, mul_one]

theorem sum_iterate_pushKernel {β : Type*} {K : α → α → ℝ} (hrow : ∀ a, ∑ c, K a c = 1)
    (φ : β → α → ℝ) (T : ℕ) (b : β) : ∑ c, (pushKernel K)^[T] φ b c = ∑ a, φ b a := by
  induction T with
  | zero => rfl
  | succ T ih => rw [Function.iterate_succ_apply', sum_pushKernel hrow, ih]

omit [Fintype β₂] [Fintype γ] in
/-- Marginalizing the side variable commutes with a kernel acting on the target. -/
theorem marg₂_pushKernel (K : α → γ → ℝ) (ψ : β₁ × β₂ → α → ℝ) :
    marg₂ (pushKernel K ψ) = pushKernel K (marg₂ ψ) := by
  funext b₂ c
  unfold marg₂ pushKernel
  simp_rw [sum_mul]
  exact sum_comm

omit [Fintype β₂] in
theorem marg₂_iterate (K : α → α → ℝ) (ψ : β₁ × β₂ → α → ℝ) (T : ℕ) :
    marg₂ ((pushKernel K)^[T] ψ) = (pushKernel K)^[T] (marg₂ ψ) := by
  induction T with
  | zero => rfl
  | succ T ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      marg₂_pushKernel, ih]

theorem isJointLaw_marg₂ {ψ : β₁ × β₂ → α → ℝ} (hψ : IsJointLaw ψ) : IsJointLaw (marg₂ ψ) where
  nonneg b₂ x := sum_nonneg fun b₁ _ => hψ.nonneg _ x
  sum_eq_one := by
    unfold marg₂
    calc ∑ b₂, ∑ x, ∑ b₁, ψ (b₁, b₂) x = ∑ b₂, ∑ b₁, ∑ x, ψ (b₁, b₂) x :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ b₁, ∑ b₂, ∑ x, ψ (b₁, b₂) x := sum_comm
      _ = ∑ q, ∑ x, ψ q x := by rw [Fintype.sum_prod_type]
      _ = 1 := hψ.sum_eq_one

end Marg

/-! ## Fano's inequality with side information -/

section Fano

variable {β₁ β₂ α : Type*} [Fintype β₁] [Fintype β₂] [Fintype α]

/-- The average error `Pr[dec(X) ≠ M]` of the decoder `dec` under the law `φ` of `(M, X)`. -/
def errProb {β : Type*} [Fintype β] [DecidableEq β] (dec : α → β) (φ : β → α → ℝ) : ℝ :=
  ∑ b, ∑ x, if dec x = b then 0 else φ b x

/-- **Fano's inequality and the chain rule.** If `M₁` is uniform on `β₁` and independent of
`M₂`, and `dec` decodes `M₁` from `X` with average error `ε`, then
`log₂|β₁| (1 - ε) - 1 + H(X | M₁, M₂) ≤ H(X | M₂)`. -/
theorem condEnt_fano_gain [DecidableEq β₁] {ψ : β₁ × β₂ → α → ℝ} (hψ : IsJointLaw ψ)
    (hunif : ∀ b₁ b₂, ∑ x, ψ (b₁, b₂) x = (Fintype.card β₁ : ℝ)⁻¹ * ∑ b₁', ∑ x, ψ (b₁', b₂) x)
    (dec : α → β₁) :
    logb 2 (Fintype.card β₁) * (1 - errProb dec (marg₁ ψ)) - 1 + condEnt ψ ≤
      condEnt (marg₂ ψ) := by
  classical
  rcases isEmpty_or_nonempty β₁ with hβ | hβ
  · exfalso
    have h := hψ.sum_eq_one
    rw [Finset.univ_eq_empty, sum_empty] at h
    exact zero_ne_one h
  -- the chain rule in both orders
  have h1 := condEnt_prod (fun (b₂ : β₂) (q : α × β₁) => ψ (q.2, b₂) q.1)
  have h2 := condEnt_prod (fun (b₂ : β₂) (q : β₁ × α) => ψ (q.1, b₂) q.2)
  dsimp only at h1 h2
  have h3 : condEnt (fun (b₂ : β₂) (q : α × β₁) => ψ (q.2, b₂) q.1) =
      condEnt (fun (b₂ : β₂) (q : β₁ × α) => ψ (q.1, b₂) q.2) := by
    rw [← condEnt_equiv_target (Equiv.prodComm β₁ α)
      (fun (b₂ : β₂) (q : β₁ × α) => ψ (q.1, b₂) q.2)]
    congr 1
  have h4 : condEnt (fun (q : β₂ × β₁) x => ψ (q.2, q.1) x) = condEnt ψ := by
    rw [← condEnt_equiv_side (Equiv.prodComm β₁ β₂) ψ]
    congr 1
  -- `H(M₁ | M₂) = log₂ |β₁|`
  set r : β₂ → ℝ := fun b₂ => ∑ b₁', ∑ x, ψ (b₁', b₂) x with hr
  have hr1 : ∑ b₂, r b₂ = 1 := by
    rw [← hψ.sum_eq_one, Fintype.sum_prod_type, sum_comm]
  have h5 : condEnt (fun (b₂ : β₂) (b₁ : β₁) => ∑ a₂, ψ (b₁, b₂) a₂) =
      logb 2 (Fintype.card β₁) := by
    have e : (fun (b₂ : β₂) (b₁ : β₁) => ∑ a₂, ψ (b₁, b₂) a₂) =
        fun b₂ _ => r b₂ * (Fintype.card β₁ : ℝ)⁻¹ := by
      funext b₂ b₁
      rw [hunif, mul_comm]
    rw [e, condEnt_uniform, hr1, one_mul]
  -- conditioning on `M₂` as well cannot increase `H(M₁ | X)`
  have h6 : condEnt (fun (q : β₂ × α) (b₁ : β₁) => ψ (b₁, q.1) q.2) ≤
      condEnt (fun (x : α) (b₁ : β₁) => ∑ b₂, ψ (b₁, b₂) x) := by
    have h := condEnt_le_garble (φ := fun (q : β₂ × α) (b₁ : β₁) => ψ (b₁, q.1) q.2)
      (fun q b₁ => hψ.nonneg _ _) (fun (q : β₂ × α) (x : α) => if q.2 = x then (1 : ℝ) else 0)
      (fun q x => by split_ifs <;> norm_num) (fun q => by simp)
    have e : (fun (x : α) (b₁ : β₁) => ∑ q : β₂ × α,
        (if q.2 = x then (1 : ℝ) else 0) * ψ (b₁, q.1) q.2) =
        fun (x : α) (b₁ : β₁) => ∑ b₂, ψ (b₁, b₂) x := by
      funext x b₁
      rw [Fintype.sum_prod_type]
      simp [ite_mul]
    rw [e] at h
    exact h
  -- Fano
  have hlaw : IsJointLaw (fun (x : α) (b₁ : β₁) => ∑ b₂, ψ (b₁, b₂) x) := by
    refine ⟨fun x b₁ => sum_nonneg fun b₂ _ => hψ.nonneg _ x, ?_⟩
    calc ∑ x, ∑ b₁, ∑ b₂, ψ (b₁, b₂) x = ∑ b₁, ∑ x, ∑ b₂, ψ (b₁, b₂) x := sum_comm
      _ = ∑ b₁, ∑ b₂, ∑ x, ψ (b₁, b₂) x := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ q, ∑ x, ψ q x := by rw [Fintype.sum_prod_type]
      _ = 1 := hψ.sum_eq_one
  have h7 := condEnt_fano hlaw dec
  have herr : (∑ x, ∑ b₁, if dec x = b₁ then (0 : ℝ) else ∑ b₂, ψ (b₁, b₂) x) =
      errProb dec (marg₁ ψ) := by
    unfold errProb marg₁
    exact sum_comm
  rw [herr] at h7
  set ε := errProb dec (marg₁ ψ)
  set L := logb 2 (Fintype.card β₁)
  have e1 : condEnt (fun (b₂ : β₂) (a₁ : α) => ∑ b₁, ψ (b₁, b₂) a₁) = condEnt (marg₂ ψ) := rfl
  rw [e1] at h1
  have hL : L * (1 - ε) = L - ε * L := by ring
  rw [hL]
  linarith

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `condEnt_fano_gain` in terms of deficits: `𝖣(X | M₂) + m₁(1 - ε) - 1 ≤ 𝖣(X | M₁, M₂)`. -/
theorem deficit_fano_gain [DecidableEq β₁] {ψ : β₁ × β₂ → (W → Bool) → ℝ} (hψ : IsJointLaw ψ)
    (hunif : ∀ b₁ b₂, ∑ x, ψ (b₁, b₂) x = (Fintype.card β₁ : ℝ)⁻¹ * ∑ b₁', ∑ x, ψ (b₁', b₂) x)
    (dec : (W → Bool) → β₁) :
    deficit (marg₂ ψ) + (logb 2 (Fintype.card β₁) * (1 - errProb dec (marg₁ ψ)) - 1) ≤
      deficit ψ := by
  have h := condEnt_fano_gain hψ hunif dec
  unfold deficit
  linarith

/-- **Fano's inequality for a uniform message.** If `M` is uniform on `β` and decoded from the
`N`-bit word `X` with average error `ε`, then `log₂|β| (1 - ε) - 1 ≤ 𝖣(X | M)`. -/
theorem deficit_fano {β : Type*} [Fintype β] [DecidableEq β] {φ : β → (W → Bool) → ℝ}
    (hφ : IsJointLaw φ) (hrow : ∀ b, ∑ x, φ b x = (Fintype.card β : ℝ)⁻¹)
    (dec : (W → Bool) → β) :
    logb 2 (Fintype.card β) * (1 - errProb dec φ) - 1 ≤ deficit φ := by
  set ψ : β × Unit → (W → Bool) → ℝ := fun q x => φ q.1 x
  have hψ : IsJointLaw ψ := by
    refine ⟨fun q x => hφ.nonneg q.1 x, ?_⟩
    rw [Fintype.sum_prod_type]
    simpa [ψ] using hφ.sum_eq_one
  have hunif : ∀ b₁ b₂, ∑ x, ψ (b₁, b₂) x =
      (Fintype.card β : ℝ)⁻¹ * ∑ b₁', ∑ x, ψ (b₁', b₂) x := by
    intro b₁ b₂
    have h1 : ∑ b₁', ∑ x, ψ (b₁', b₂) x = 1 := hφ.sum_eq_one
    rw [h1, mul_one]
    exact hrow b₁
  have h := deficit_fano_gain hψ hunif dec
  have he : errProb dec (marg₁ ψ) = errProb dec φ := by
    unfold errProb marg₁
    simp [ψ]
  have hd : deficit ψ = deficit φ := by
    unfold deficit
    rw [← condEnt_equiv_side (Equiv.prodPUnit β) ψ]
    rfl
  have h0 := deficit_nonneg (isJointLaw_marg₂ hψ)
  rw [he, hd] at h
  linarith

end Fano

/-! ## Prepared laws and the two budgets -/

section Budget

variable {V : Type*} [Fintype V] [DecidableEq V] {β : Type*} [Fintype β]

/-- `ν a` is a law of `X₀` for every message `a`. -/
structure IsPrep (ν : β → Config V → ℝ) : Prop where
  nonneg : ∀ a x, 0 ≤ ν a x
  sum_eq_one : ∀ a, ∑ x, ν a x = 1

/-- The joint law of `(M, X₀)` for `M` uniform on `β` and `X₀ ∼ ν_M`. -/
def prepLaw (ν : β → Config V → ℝ) (a : β) (x : Config V) : ℝ := (Fintype.card β : ℝ)⁻¹ * ν a x

/-- **Eq. (average)**: `B_avg = E_a D(ν_a ‖ u)` (bits). -/
def avgBudget (ν : β → Config V → ℝ) : ℝ :=
  (Fintype.card β : ℝ)⁻¹ * ∑ a, klDiv (ν a) uniformLaw

/-- **Eq. (peak)**: `B_peak = log max_{a,x} 2^n ν_a(x)`. -/
def peakBudget (ν : β → Config V → ℝ) : ℝ :=
  logb 2 (2 ^ Fintype.card V * ⨆ q : β × Config V, ν q.1 q.2)

theorem sum_prepLaw {ν : β → Config V → ℝ} (hν : IsPrep ν) (a : β) :
    ∑ x, prepLaw ν a x = (Fintype.card β : ℝ)⁻¹ := by
  unfold prepLaw
  rw [← mul_sum, hν.sum_eq_one, mul_one]

theorem isJointLaw_prepLaw [Nonempty β] {ν : β → Config V → ℝ} (hν : IsPrep ν) :
    IsJointLaw (prepLaw ν) where
  nonneg a x := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hν.nonneg a x)
  sum_eq_one := by
    calc ∑ a, ∑ x, prepLaw ν a x = ∑ _a : β, (Fintype.card β : ℝ)⁻¹ :=
          sum_congr rfl fun a _ => sum_prepLaw hν a
      _ = 1 := by
          rw [sum_const, card_univ, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

theorem kl_term (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t * logb 2 (t / ((2 : ℝ) ^ n)⁻¹) = n * t - negMulLog t / log 2 := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_inv_eq_mul, logb_mul ht'.ne' h2.ne', logb_pow, logb_self_eq_one one_lt_two, negMulLog,
    logb]
  field_simp
  ring

/-- `B_avg = n - H(X₀ | M)`, the second form in eq. (average). -/
theorem avgBudget_eq [Nonempty β] {ν : β → Config V → ℝ} (hν : IsPrep ν) :
    avgBudget ν = deficit (prepLaw ν) := by
  have hc : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hK : ∀ a, klDiv (ν a) uniformLaw =
      Fintype.card V - (∑ x, negMulLog (ν a x)) / log 2 := by
    intro a
    unfold klDiv uniformLaw
    simp_rw [kl_term _ (hν.nonneg a _)]
    rw [sum_sub_distrib, ← mul_sum, hν.sum_eq_one, mul_one, sum_div]
  have hG : ∀ a, gEnt (fun x => (Fintype.card β : ℝ)⁻¹ * ν a x) =
      (Fintype.card β : ℝ)⁻¹ * ∑ x, negMulLog (ν a x) := by
    intro a
    rw [gEnt_mul]
    unfold gEnt
    rw [hν.sum_eq_one, negMulLog_one, sub_zero]
  unfold avgBudget deficit condEnt prepLaw
  simp_rw [hK, hG]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_div]
  field_simp

theorem avgBudget_nonneg [Nonempty β] {ν : β → Config V → ℝ} (hν : IsPrep ν) :
    0 ≤ avgBudget ν := by
  rw [avgBudget_eq hν]
  exact deficit_nonneg (isJointLaw_prepLaw hν)

/-- `B_avg ≤ B_peak`. -/
theorem avgBudget_le_peakBudget [Nonempty β] {ν : β → Config V → ℝ} (hν : IsPrep ν) :
    avgBudget ν ≤ peakBudget ν := by
  set M := ⨆ q : β × Config V, ν q.1 q.2 with hM
  have hle : ∀ a x, ν a x ≤ M := fun a x =>
    le_ciSup (f := fun q : β × Config V => ν q.1 q.2) (Set.finite_range _).bddAbove (a, x)
  have hn : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  have hK : ∀ a, klDiv (ν a) uniformLaw ≤ peakBudget ν := by
    intro a
    unfold klDiv uniformLaw peakBudget
    rw [← hM]
    calc ∑ x, ν a x * logb 2 (ν a x / ((2 : ℝ) ^ Fintype.card V)⁻¹)
        ≤ ∑ x, ν a x * logb 2 (2 ^ Fintype.card V * M) := by
          refine sum_le_sum fun x _ => ?_
          rcases (hν.nonneg a x).eq_or_lt with h | h
          · rw [← h]; simp
          refine mul_le_mul_of_nonneg_left ?_ h.le
          rw [div_inv_eq_mul, mul_comm]
          exact logb_le_logb_of_le one_lt_two (by positivity)
            (mul_le_mul_of_nonneg_left (hle a x) hn.le)
      _ = logb 2 (2 ^ Fintype.card V * M) := by rw [← sum_mul, hν.sum_eq_one, one_mul]
  unfold avgBudget
  have hc : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 Fintype.card_pos
  calc (Fintype.card β : ℝ)⁻¹ * ∑ a, klDiv (ν a) uniformLaw
      ≤ (Fintype.card β : ℝ)⁻¹ * ∑ _a : β, peakBudget ν :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hK a) (inv_nonneg.2 hc.le)
    _ = peakBudget ν := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end Budget

/-! ## Eq. (mixcost) -/

section Mixcost

variable {β W : Type*} [Fintype β] [Fintype W] [DecidableEq W]

theorem negMulLog_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    negMulLog (s + t) ≤ negMulLog s + negMulLog t := by
  have h := negMulLog_add_sub hs ht
  have h1 : 0 ≤ s * log ((s + t) / s) := by
    rcases hs.eq_or_lt with rfl | hs'
    · simp
    exact mul_nonneg hs (log_nonneg ((le_div_iff₀ hs').2 (by linarith)))
  have h2 : 0 ≤ t * log ((s + t) / t) := by
    rcases ht.eq_or_lt with rfl | ht'
    · simp
    exact mul_nonneg ht (log_nonneg ((le_div_iff₀ ht').2 (by linarith)))
  linarith

/-- Splitting a law in two parts raises `gEnt` by at most the entropy of the split. -/
theorem gEnt_add_le_split {α : Type*} [Fintype α] {v w : α → ℝ} (hv : ∀ a, 0 ≤ v a)
    (hw : ∀ a, 0 ≤ w a) :
    gEnt (fun a => v a + w a) ≤ gEnt v + gEnt w +
      (negMulLog (∑ a, v a) + negMulLog (∑ a, w a) - negMulLog (∑ a, v a + ∑ a, w a)) := by
  unfold gEnt
  rw [sum_add_distrib]
  have h : ∑ a, negMulLog (v a + w a) ≤ ∑ a, negMulLog (v a) + ∑ a, negMulLog (w a) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => negMulLog_add_le (hv a) (hw a)
  linarith

/-- **Eq. (mixcost).** Let `φ` be the law of `(M, X₀)` and `φ₁ ≤ φ` the part of it on which an
event (joint success) occurs, of probability `τ > 0`; the conditioned law is `φ₁ / τ`. Then
`τ 𝖣̂(X₀ | M) ≤ 𝖣(X₀ | M) + h(τ)` (with `avgBudget_eq`, `≤ B_avg + h(τ)`). -/
theorem mixcost {φ φ₁ : β → (W → Bool) → ℝ} (hφ : IsJointLaw φ) (h₁ : ∀ b x, 0 ≤ φ₁ b x)
    (h₁φ : ∀ b x, φ₁ b x ≤ φ b x) {τ : ℝ} (hτ : τ = ∑ b, ∑ x, φ₁ b x) (hτ0 : 0 < τ) :
    τ * deficit (fun b x => τ⁻¹ * φ₁ b x) ≤ deficit φ + binEntBits τ := by
  set φ₀ : β → (W → Bool) → ℝ := fun b x => φ b x - φ₁ b x
  have h₀ : ∀ b x, 0 ≤ φ₀ b x := fun b x => sub_nonneg.2 (h₁φ b x)
  set V₁ : β → ℝ := fun b => ∑ x, φ₁ b x
  set V₀ : β → ℝ := fun b => ∑ x, φ₀ b x
  have hV₁ : ∑ b, V₁ b = τ := hτ.symm
  have hV₀ : ∑ b, V₀ b = 1 - τ := by
    simp only [V₀, φ₀, sum_sub_distrib]
    rw [hφ.sum_eq_one, ← hτ]
  have hl := log_two_pos'
  -- per message: split the law into the success and failure parts
  have hsplit : ∀ b, gEnt (φ b) ≤ gEnt (φ₁ b) + gEnt (φ₀ b) +
      (negMulLog (V₁ b) + negMulLog (V₀ b) - negMulLog (V₁ b + V₀ b)) := by
    intro b
    have e : φ b = fun x => φ₁ b x + φ₀ b x := by
      funext x; simp only [φ₀]; ring
    rw [e]
    exact gEnt_add_le_split (h₁ b) (h₀ b)
  -- the entropy of the split given `M` is at most `h(τ)`
  have hS : ∑ b, (negMulLog (V₁ b) + negMulLog (V₀ b) - negMulLog (V₁ b + V₀ b)) ≤
      negMulLog τ + negMulLog (1 - τ) := by
    have hv : ∀ b (i : Bool), 0 ≤ (if i then V₁ b else V₀ b) := fun b i => by
      cases i
      · exact sum_nonneg fun x _ => h₀ b x
      · exact sum_nonneg fun x _ => h₁ b x
    have h := gEnt_sum_le univ (fun b (i : Bool) => if i then V₁ b else V₀ b)
      (fun b i => hv b i)
    simp only [gEnt, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
    rw [hV₁, hV₀, add_sub_cancel, negMulLog_one, sub_zero] at h
    convert h using 2
  -- the failure part has entropy at most `(1 - τ) n`
  have hF : ∑ b, gEnt (φ₀ b) ≤ (1 - τ) * (Fintype.card W * log 2) := by
    calc ∑ b, gEnt (φ₀ b) ≤ ∑ b, V₀ b * log (Fintype.card (W → Bool)) :=
          sum_le_sum fun b _ => gEnt_le (h₀ b)
      _ = (1 - τ) * (Fintype.card W * log 2) := by
          rw [← sum_mul, hV₀, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
            log_pow]
  have hsum : ∑ b, gEnt (φ b) ≤ ∑ b, gEnt (φ₁ b) + (1 - τ) * (Fintype.card W * log 2) +
      (negMulLog τ + negMulLog (1 - τ)) := by
    have := sum_le_sum fun b (_ : b ∈ univ) => hsplit b
    rw [sum_add_distrib, sum_add_distrib] at this
    linarith
  have hhat : condEnt (fun b x => τ⁻¹ * φ₁ b x) = τ⁻¹ * condEnt φ₁ := by
    unfold condEnt
    simp_rw [gEnt_mul]
    rw [← mul_sum, mul_div_assoc]
  have hbin : binEntBits τ = (negMulLog τ + negMulLog (1 - τ)) / log 2 := by
    unfold binEntBits
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have e1 : condEnt φ * log 2 = ∑ b, gEnt (φ b) := div_mul_cancel₀ _ hl.ne'
  have e2 : condEnt φ₁ * log 2 = ∑ b, gEnt (φ₁ b) := div_mul_cancel₀ _ hl.ne'
  have e3 : binEntBits τ * log 2 = negMulLog τ + negMulLog (1 - τ) := by
    rw [hbin]; exact div_mul_cancel₀ _ hl.ne'
  have key : condEnt φ ≤ condEnt φ₁ + (1 - τ) * Fintype.card W + binEntBits τ := by
    refine le_of_mul_le_mul_right ?_ hl
    rw [add_mul, add_mul, e1, e2, e3]
    linarith
  unfold deficit
  rw [hhat, mul_sub, ← mul_assoc, mul_inv_cancel₀ hτ0.ne', one_mul]
  linarith

end Mixcost

end Irrev.Bridge.Local
