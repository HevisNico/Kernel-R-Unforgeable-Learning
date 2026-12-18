import IrrevBridgeAchChainWords

/-! # Effective codes as schemes of the model

Sections "From the matrix to an autonomous memory" and "The effective observations at each
deadline" of `bridge.tex`, for an abstract rule of the form (construction). The configurations
are split by `sp : Config V ≃ Word ι × ρ` into a word on the active sites and inactive data, and
the kernel is `P(x, y) = |ρ|⁻¹ nz W p (y_act - x_act ∘ σ)` (`SplitKernel`): on the active sites
`X_{t+1} = L₀ X_t ⊕ U_t ⊕ E_t` with `U_t` uniform on `W`, and the inactive data are reset to
uniform data.

* `iterate_pushKernel_liftL`: the inactive part stays uniform and independent, and the active
  part follows the word kernel of `IrrevBridgeAchChainWords`; `iterate_pushKernel_effective`:
  **eq. (effective)**, `L₀^{-t} X_t = X₀ ⊕ W_t ⊕ E^{(t)}` for `t ≥ 1`.
* `mkDecs`: the decoder at the deadline `T_i` undoes `L₀^{T_i}` and applies the word decoder;
  it is deterministic.
* `stageErrs_mkDecs`: **the stage errors of the scheme are the effective errors** `effErrs`
  (eq. (effective) at every deadline, earlier words summed out on both sides).
* `prepL prep`: the prepared law, uniform on `prep a` on the active sites and uniform on the
  inactive data; with `|prep a| = c` for all `a`, both budgets equal `N - log₂ c`, `N` the
  number of active sites (`avgBudget_prepL`, `peakBudget_prepL`).
* `exists_deadlineScheme`: every effective code is realized by a `DeadlineScheme` with the same
  errors and these costs, for every system of the model with this kernel.
* `toStorage`: a scheme with one deadline is a `StorageScheme` with the same error and costs.
-/

noncomputable section

namespace Irrev.Bridge.Ach.Chain

open Finset Real Irrev Irrev.Cap

section Split

variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : Type} [Fintype ρ] (sp : Config V ≃ Word ι × ρ)

/-- A law of `(M, word)` on the active sites, with independent uniform inactive data. -/
def liftL {β : Type*} (φ : β → Word ι → ℝ) (b : β) (y : Config V) : ℝ :=
  (Fintype.card ρ : ℝ)⁻¹ * φ b (sp y).1

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
include sp in
theorem card_rho_pos : 0 < Fintype.card ρ :=
  Fintype.card_pos_iff.2 ⟨(sp fun _ => false).2⟩

theorem sum_config (f : Config V → ℝ) : ∑ y, f y = ∑ z, ∑ r, f (sp.symm (z, r)) := by
  rw [← sp.symm.sum_comp, Fintype.sum_prod_type]

theorem sum_liftL (g : Word ι → ℝ) : ∑ y, (Fintype.card ρ : ℝ)⁻¹ * g (sp y).1 = ∑ z, g z := by
  rw [sum_config sp]
  refine sum_congr rfl fun z _ => ?_
  simp only [Equiv.apply_symm_apply, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (card_rho_pos sp).ne'), one_mul]

/-- **The rule (construction) after the split**: on the active sites
`X_{t+1} = L₀ X_t ⊕ U_t ⊕ E_t` (`L₀ x = x ∘ σ`, `U_t` uniform on `W`, flips of rate `p`), the
inactive data are reset to uniform data. -/
def SplitKernel (W : Submodule (ZMod 2) (Word ι)) (p : ℝ) (σ : Equiv.Perm ι)
    (P : Config V → Config V → ℝ) : Prop :=
  ∀ x y, P x y = (Fintype.card ρ : ℝ)⁻¹ * nz W p ((sp y).1 - (sp x).1 ∘ σ)

variable {sp} {W : Submodule (ZMod 2) (Word ι)} {p : ℝ} {σ : Equiv.Perm ι}
  {P : Config V → Config V → ℝ}

theorem pushKernel_liftL (hP : SplitKernel sp W p σ P) {β : Type*} (φ : β → Word ι → ℝ) :
    Local.pushKernel P (liftL sp φ) =
      liftL sp (Local.pushKernel (fun x y => nz W p (y - x ∘ σ)) φ) := by
  funext b y
  unfold SplitKernel at hP
  unfold Local.pushKernel liftL
  simp_rw [hP]
  calc ∑ x, (Fintype.card ρ : ℝ)⁻¹ * φ b (sp x).1 *
        ((Fintype.card ρ : ℝ)⁻¹ * nz W p ((sp y).1 - (sp x).1 ∘ σ))
      = (Fintype.card ρ : ℝ)⁻¹ * ∑ x, (Fintype.card ρ : ℝ)⁻¹ *
          (φ b (sp x).1 * nz W p ((sp y).1 - (sp x).1 ∘ σ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = (Fintype.card ρ : ℝ)⁻¹ * ∑ z, φ b z * nz W p ((sp y).1 - z ∘ σ) := by
        rw [sum_liftL sp (fun z => φ b z * nz W p ((sp y).1 - z ∘ σ))]

/-- The inactive part stays uniform and independent; the active part follows the word
kernel. -/
theorem iterate_pushKernel_liftL (hP : SplitKernel sp W p σ P) {β : Type*}
    (φ : β → Word ι → ℝ) (T : ℕ) :
    (Local.pushKernel P)^[T] (liftL sp φ) =
      liftL sp ((Local.pushKernel fun x y => nz W p (y - x ∘ σ))^[T] φ) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih, pushKernel_liftL hP, Function.iterate_succ_apply']

/-- **Eq. (effective) for the scheme.** From a law `ψ` of `(M, X₀ on the active sites)` with
uniform inactive data, after `t = T + 1 ≥ 1` steps the inactive data are still uniform and
independent, and `L₀^{-t} X_t` on the active sites is the output of the effective channel
`X₀ ⊕ W_t ⊕ E^{(t)}` at flip rate `p_t`. -/
theorem iterate_pushKernel_effective (hσ : InvW W σ) (hP : SplitKernel sp W p σ P) {β : Type*}
    (ψ : β → Word ι → ℝ) (T : ℕ) :
    (Local.pushKernel P)^[T + 1] (liftL sp ψ) = fun b y => (Fintype.card ρ : ℝ)⁻¹ *
      ∑ x₀, ψ b x₀ * chan W (ptime p (T + 1)) x₀ ((sp y).1 ∘ ⇑(σ ^ (T + 1))⁻¹) := by
  rw [iterate_pushKernel_liftL hP, iterate_pushKernel_nz hσ]
  funext b y
  unfold liftL
  congr 1
  refine sum_congr rfl fun x₀ _ => ?_
  rw [chan_eq_nz, ← nz_comp (hσ.pow (T + 1)) _ ((sp y).1 ∘ ⇑(σ ^ (T + 1))⁻¹ - x₀)]
  congr 2
  funext i
  simp

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
theorem marg₂_liftL {β₁ β₂ : Type*} [Fintype β₁] (ψ : β₁ × β₂ → Word ι → ℝ) :
    Local.marg₂ (liftL sp ψ) = liftL sp (fun b x₀ => ∑ a₁, ψ (a₁, b) x₀) := by
  funext b y
  unfold Local.marg₂ liftL
  rw [mul_sum]

variable (sp σ) in
/-- **The decoders of the scheme**: at the deadline `T_i = t + Δ_i` undo the known permutation
`L₀^{T_i}` of the active sites and apply the word decoder. They are deterministic. -/
def mkDecs : (L : List (ℕ × ℕ)) → ℕ → WDecs ι L → Decs V L
  | [], _, .nil => .nil
  | x :: L, t, .cons d ds =>
    .cons (fun y a => if d ((sp y).1 ∘ ⇑(σ ^ (t + x.2))⁻¹) = a then 1 else 0)
      (fun _ _ => by split_ifs <;> norm_num)
      (fun _ => by rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)])
      (mkDecs L (t + x.2) ds)

/-- The error of one decoder of the scheme is the error of the word decoder on the effective
channel at the same deadline. -/
theorem randErr_mkDec (hσ : InvW W σ) (hP : SplitKernel sp W p σ P) {β₁ β₂ : Type}
    [Fintype β₁] [DecidableEq β₁] [Fintype β₂] (ψ : β₁ × β₂ → Word ι → ℝ) (d : Word ι → β₁)
    (T : ℕ) :
    randErr (fun y a => if d ((sp y).1 ∘ ⇑(σ ^ (T + 1))⁻¹) = a then (1 : ℝ) else 0)
        (Local.marg₁ ((Local.pushKernel P)^[T + 1] (liftL sp ψ))) =
      ∑ a : β₁ × β₂, ∑ x₀, ψ a x₀ *
        ∑ y, chan W (ptime p (T + 1)) x₀ y * (if d y = a.1 then 0 else 1) := by
  rw [iterate_pushKernel_liftL hP, iterate_pushKernel_nz hσ]
  set τ := σ ^ (T + 1) with hτ
  set q := ptime p (T + 1)
  have hτW : InvW W τ := hσ.pow (T + 1)
  unfold randErr Local.marg₁ liftL
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a₁ _ => ?_
  set G : Word ι → ℝ := fun z => (∑ b, ∑ x₀, ψ (a₁, b) x₀ * nz W q (z - x₀ ∘ ⇑τ)) *
    (1 - if d (z ∘ ⇑τ⁻¹) = a₁ then 1 else 0) with hG
  calc ∑ y, (∑ b, (Fintype.card ρ : ℝ)⁻¹ *
          ∑ x₀, ψ (a₁, b) x₀ * nz W q ((sp y).1 - x₀ ∘ ⇑τ)) *
        (1 - if d ((sp y).1 ∘ ⇑τ⁻¹) = a₁ then 1 else 0)
      = ∑ y, (Fintype.card ρ : ℝ)⁻¹ * G (sp y).1 := by
        refine sum_congr rfl fun y _ => ?_
        rw [hG, ← mul_sum]
        ring
    _ = ∑ z, G z := sum_liftL sp G
    _ = ∑ z, G (z ∘ ⇑τ) := ((compEquiv τ).sum_comp G).symm
    _ = ∑ z, ∑ b, ∑ x₀, ψ (a₁, b) x₀ * (nz W q (z - x₀) * (if d z = a₁ then 0 else 1)) := by
        refine sum_congr rfl fun z _ => ?_
        have h1 : ∀ x₀ : Word ι, nz W q (z ∘ ⇑τ - x₀ ∘ ⇑τ) = nz W q (z - x₀) := fun x₀ =>
          nz_comp hτW q (z - x₀)
        have h2 : z ∘ ⇑τ ∘ ⇑τ⁻¹ = z := by
          rw [← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, Function.comp_id]
        simp only [hG, h1, Function.comp_assoc, h2, sum_mul]
        refine sum_congr rfl fun b _ => sum_congr rfl fun x₀ _ => ?_
        split_ifs <;> ring
    _ = ∑ b, ∑ x₀, ψ (a₁, b) x₀ *
          ∑ y, chan W q x₀ y * (if d y = (a₁, b).1 then 0 else 1) := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun x₀ _ => ?_
        rw [mul_sum]
        rfl

/-- **The stage errors of the scheme are the effective errors.** From a law `ψ` of
`(M, X₀ on the active sites)` extended by uniform inactive data, after `t` steps, the errors of
the decoders `mkDecs` at the deadlines `t + T_i` are the errors `effErrs` of the word decoders
on the effective channel. -/
theorem stageErrs_mkDecs (hσ : InvW W σ) (hP : SplitKernel sp W p σ P) :
    ∀ (L : List (ℕ × ℕ)) (t : ℕ) (ψ : Msg L → Word ι → ℝ) (ds : WDecs ι L),
      (∀ x ∈ L, 1 ≤ x.2) →
      stageErrs P L ((Local.pushKernel P)^[t] (liftL sp ψ)) (mkDecs sp σ L t ds) =
        effErrs W p L t ψ ds
  | [], _, _, .nil, _ => rfl
  | x :: L, t, ψ, .cons d ds, hL => by
    obtain ⟨T, hT⟩ : ∃ T, t + x.2 = T + 1 :=
      ⟨t + x.2 - 1, by have := hL x (by simp); omega⟩
    have e : (Local.pushKernel P)^[x.2] ((Local.pushKernel P)^[t] (liftL sp ψ)) =
        (Local.pushKernel P)^[t + x.2] (liftL sp ψ) := by
      rw [← Function.iterate_add_apply, Nat.add_comm]
    simp only [mkDecs, stageErrs, effErrs]
    erw [e]
    congr 1
    · rw [hT]
      exact randErr_mkDec hσ hP (ψ : Fin x.1 × Msg L → Word ι → ℝ) d T
    · erw [Local.marg₂_iterate, marg₂_liftL]
      exact stageErrs_mkDecs hσ hP L (t + x.2) _ ds fun y hy => hL y (List.mem_cons_of_mem _ hy)

end Split

/-! ## The prepared laws and their costs -/

section Prep

variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : Type} [Fintype ρ] (sp : Config V ≃ Word ι × ρ) {β : Type} [Fintype β]

/-- The prepared law of `X₀` given `M = a`: uniform on `prep a` on the active sites, with
independent uniform inactive data. -/
def prepL (prep : β → Finset (Word ι)) (a : β) (y : Config V) : ℝ :=
  liftL sp (fun a => unifSet (prep a)) a y

omit [DecidableEq ι] in
theorem unifSet_nonneg (A : Finset (Word ι)) (x : Word ι) : 0 ≤ unifSet A x := by
  unfold unifSet
  split_ifs <;> positivity

theorem sum_unifSet {A : Finset (Word ι)} (hA : A.Nonempty) : ∑ x, unifSet A x = 1 := by
  classical
  unfold unifSet
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast hA.card_pos.ne')]

omit [Fintype β] in
theorem isPrep_prepL {prep : β → Finset (Word ι)} (hne : ∀ a, (prep a).Nonempty) :
    Local.IsPrep (prepL sp prep) where
  nonneg _ _ := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (unifSet_nonneg _ _)
  sum_eq_one a := by
    show ∑ y, (Fintype.card ρ : ℝ)⁻¹ * unifSet (prep a) (sp y).1 = 1
    rw [sum_liftL sp (unifSet (prep a)), sum_unifSet (hne a)]

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
/-- The joint law of `(M, X₀)` is `prepJoint` on the active sites, with uniform inactive data. -/
theorem prepLaw_prepL {L : List (ℕ × ℕ)} (prep : Msg L → Finset (Word ι)) :
    Local.prepLaw (prepL sp prep) = liftL sp (prepJoint prep) := by
  funext a y
  unfold Local.prepLaw prepL liftL prepJoint
  ring

include sp in
/-- `2^n = 2^N |ρ|`. -/
theorem two_pow_card : (2 : ℝ) ^ Fintype.card V = 2 ^ Fintype.card ι * Fintype.card ρ := by
  have h := Fintype.card_congr sp
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, ZMod.card] at h
  exact_mod_cast h

variable {sp} {prep : β → Finset (Word ι)} {c : ℕ}

omit [Fintype V] [DecidableEq V] [DecidableEq ι] [Fintype β] in
theorem prepL_eq (hc : ∀ a, #(prep a) = c) (a : β) (y : Config V) :
    prepL sp prep a y = if (sp y).1 ∈ prep a then ((c : ℝ) * Fintype.card ρ)⁻¹ else 0 := by
  show (Fintype.card ρ : ℝ)⁻¹ * unifSet (prep a) (sp y).1 = _
  unfold unifSet
  rw [hc a]
  split_ifs
  · rw [mul_inv, mul_comm]
  · rw [mul_zero]

omit [Fintype β] in
/-- `D(ν_a ‖ u) = N - log₂ c` for the uniform law on a set of `c` words. -/
theorem klDiv_prepL (hc0 : 0 < c) (hc : ∀ a, #(prep a) = c) (a : β) :
    klDiv (prepL sp prep a) uniformLaw = Fintype.card ι - logb 2 c := by
  have hne : ∀ a, (prep a).Nonempty := fun a => card_pos.1 (by rw [hc a]; exact hc0)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hρ : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast card_rho_pos sp
  have hterm : ∀ y, prepL sp prep a y * logb 2 (prepL sp prep a y / uniformLaw y) =
      prepL sp prep a y * logb 2 ((2 : ℝ) ^ Fintype.card ι / c) := by
    intro y
    rw [prepL_eq hc]
    split_ifs
    · congr 2
      unfold uniformLaw
      rw [two_pow_card sp]
      field_simp
    · rw [zero_mul, zero_mul]
  unfold klDiv
  rw [sum_congr rfl fun y _ => hterm y, ← sum_mul, (isPrep_prepL sp hne).sum_eq_one a, one_mul,
    logb_div (by positivity) hc'.ne', logb_pow, logb_self_eq_one one_lt_two, mul_one]

/-- **The average budget** (average) of the prepared laws: `B_avg = N - log₂ c`. -/
theorem avgBudget_prepL [Nonempty β] (hc0 : 0 < c) (hc : ∀ a, #(prep a) = c) :
    Local.avgBudget (prepL sp prep) = Fintype.card ι - logb 2 c := by
  unfold Local.avgBudget
  simp_rw [klDiv_prepL hc0 hc]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

/-- **The pointwise budget** (peak) of the prepared laws: `B_∞ = N - log₂ c`. -/
theorem peakBudget_prepL [Nonempty β] (hc0 : 0 < c) (hc : ∀ a, #(prep a) = c) :
    Local.peakBudget (prepL sp prep) = Fintype.card ι - logb 2 c := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hρ : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast card_rho_pos sp
  have hsup : ⨆ q : β × Config V, prepL sp prep q.1 q.2 = ((c : ℝ) * Fintype.card ρ)⁻¹ := by
    apply le_antisymm
    · refine ciSup_le fun q => ?_
      rw [prepL_eq hc]
      split_ifs
      · exact le_rfl
      · positivity
    · obtain ⟨a⟩ := ‹Nonempty β›
      obtain ⟨z, hz⟩ := card_pos.1 (by rw [hc a]; exact hc0 : 0 < #(prep a))
      refine le_ciSup_of_le (Set.finite_range _).bddAbove (a, sp.symm (z, (sp fun _ => false).2))
        (le_of_eq ?_)
      rw [prepL_eq hc, Equiv.apply_symm_apply, ite_eq_left hz]
  unfold Local.peakBudget
  rw [hsup, two_pow_card sp,
    show (2 : ℝ) ^ Fintype.card ι * Fintype.card ρ * ((c : ℝ) * Fintype.card ρ)⁻¹ =
      2 ^ Fintype.card ι / c by field_simp,
    logb_div (by positivity) hc'.ne', logb_pow, logb_self_eq_one one_lt_two, mul_one]

end Prep

/-! ## Every effective code is realized by a scheme -/

section Realize

variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : Type} [Fintype ρ] {sp : Config V ≃ Word ι × ρ} {W : Submodule (ZMod 2) (Word ι)}
  {p : ℝ} {σ : Equiv.Perm ι} {P : Config V → Config V → ℝ}

/-- **Every effective code is realized by a scheme.** For a system `P` of the model (dyn) at
radius `R` with `uP = u` and (privacy) at width `k`, whose kernel is the rule (construction)
(`SplitKernel`, with `L₀ W = W`): for every list of pairs `(|M_i|, Δ_i)`, prepared sets of the
same size `c > 0` and word decoders, there is a `DeadlineScheme` with the kernel `P`, the errors
`effErrs` of the word code on the effective channel, and both costs `N - log₂ c`. -/
theorem exists_deadlineScheme (G : SimpleGraph V) {R k : ℕ}
    (hsys : Upper.IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) (hσ : InvW W σ)
    (hP : SplitKernel sp W p σ P) (L : List (ℕ × ℕ)) (hw : ∀ x ∈ L, 0 < x.1)
    (hg : ∀ x ∈ L, 1 ≤ x.2) (prep : Msg L → Finset (Word ι)) {c : ℕ} (hc0 : 0 < c)
    (hc : ∀ a, #(prep a) = c) (ds : WDecs ι L) :
    ∃ s : DeadlineScheme G p R k L, s.P = P ∧ s.errs = effErrs W p L 0 (prepJoint prep) ds ∧
      ∀ cc : PrepCost, s.cost cc = Fintype.card ι - logb 2 c := by
  have hne : ∀ a, (prep a).Nonempty := fun a => card_pos.1 (by rw [hc a]; exact hc0)
  have : Nonempty (Msg L) := msg_nonempty L hw
  let s : DeadlineScheme G p R k L :=
    { P := P
      sys := hsys
      priv := hpriv
      words_pos := hw
      gaps_pos := hg
      ν := prepL sp prep
      prep := isPrep_prepL sp hne
      dec := mkDecs sp σ L 0 ds }
  refine ⟨s, rfl, ?_, ?_⟩
  · show stageErrs P L (Local.prepLaw (prepL sp prep)) (mkDecs sp σ L 0 ds) = _
    rw [prepLaw_prepL]
    exact stageErrs_mkDecs hσ hP L 0 (prepJoint prep) ds hg
  · intro cc
    cases cc
    · exact avgBudget_prepL hc0 hc
    · exact peakBudget_prepL hc0 hc

end Realize

/-! ## One deadline: storage schemes -/

section Storage

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : ℝ} {R k : ℕ}

/-- `Msg [(M, T)]` is `Fin M`. -/
def msgOne (M T : ℕ) : Msg [(M, T)] ≃ Fin M := Equiv.prodPUnit (Fin M)

/-- The first decoder of a list of decoders. -/
def decsHead {x : ℕ × ℕ} {L : List (ℕ × ℕ)} : Decs V (x :: L) → Config V → Fin x.1 → ℝ
  | .cons d _ _ _ => d

omit [Fintype V] [DecidableEq V] in
theorem decsHead_nonneg {x : ℕ × ℕ} {L : List (ℕ × ℕ)} :
    ∀ (D : Decs V (x :: L)) (y : Config V) (a : Fin x.1), 0 ≤ decsHead D y a
  | .cons _ h _ _ => h

omit [Fintype V] [DecidableEq V] in
theorem decsHead_sum {x : ℕ × ℕ} {L : List (ℕ × ℕ)} :
    ∀ (D : Decs V (x :: L)) (y : Config V), ∑ a, decsHead D y a = 1
  | .cons _ _ h _ => h

theorem stageErrs_one (P : Config V → Config V → ℝ) {M T : ℕ}
    (ψ : Msg [(M, T)] → Config V → ℝ) (D : Decs V [(M, T)]) :
    stageErrs P [(M, T)] ψ D =
      [randErr (decsHead D)
        (Local.marg₁ (β₁ := Fin M) (β₂ := Msg []) ((Local.pushKernel P)^[T] ψ))] := by
  match D with
  | .cons _ _ _ .nil => rfl

theorem iterate_pushKernel_comp {α : Type*} [Fintype α] (K : α → α → ℝ) {β β' : Type*}
    (f : β' → β) (Ψ : β → α → ℝ) (T : ℕ) :
    (fun b' => (Local.pushKernel K)^[T] Ψ (f b')) =
      (Local.pushKernel K)^[T] (fun b' => Ψ (f b')) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- **A scheme with one deadline is a storage scheme**: the same system, message set `Fin M`,
prepared laws and decoder. -/
def toStorage {M T : ℕ} (s : DeadlineScheme G p R k [(M, T)]) :
    StorageScheme G p R k where
  M := M
  pos := s.words_pos (M, T) (List.mem_singleton_self _)
  P := s.P
  sys := s.sys
  priv := s.priv
  ν a := s.ν ((msgOne M T).symm a)
  prep := ⟨fun _ x => s.prep.nonneg _ x, fun _ => s.prep.sum_eq_one _⟩
  dec := decsHead s.dec
  dec_nonneg := decsHead_nonneg s.dec
  dec_sum := decsHead_sum s.dec

theorem toStorage_M {M T : ℕ} (s : DeadlineScheme G p R k [(M, T)]) :
    (toStorage s).M = M := rfl

/-- The error of the storage scheme is the error of the scheme at its deadline. -/
theorem errs_toStorage {M T : ℕ} (s : DeadlineScheme G p R k [(M, T)]) :
    s.errs = [(toStorage s).err T] := by
  unfold DeadlineScheme.errs StorageScheme.err StorageScheme.law
  rw [stageErrs_one]
  congr 2
  funext a y
  unfold Local.marg₁
  rw [Fintype.sum_eq_single (show Msg [] from ()) fun b hb => (hb rfl).elim]
  have h := congrFun (congrFun (iterate_pushKernel_comp s.P (msgOne M T).symm
    (Local.prepLaw s.ν) T) a) y
  have e2 : (fun b' => Local.prepLaw s.ν ((msgOne M T).symm b')) =
      Local.prepLaw (toStorage s).ν := by
    funext a' y'
    unfold Local.prepLaw
    rw [Fintype.card_congr (msgOne M T)]
    rfl
  refine h.trans ?_
  rw [e2]
  rfl

/-- The costs of the storage scheme are those of the scheme. -/
theorem cost_toStorage {M T : ℕ} (s : DeadlineScheme G p R k [(M, T)])
    (cc : PrepCost) : (toStorage s).cost cc = s.cost cc := by
  cases cc
  · show Local.avgBudget (fun a => s.ν ((msgOne M T).symm a)) = Local.avgBudget s.ν
    unfold Local.avgBudget
    rw [Fintype.card_congr (msgOne M T), Equiv.sum_comp (msgOne M T).symm
      (fun q => klDiv (s.ν q) uniformLaw)]
  · show Local.peakBudget (fun a => s.ν ((msgOne M T).symm a)) = Local.peakBudget s.ν
    unfold Local.peakBudget
    congr 2
    exact Equiv.iSup_congr (((msgOne M T).symm).prodCongr (Equiv.refl _)) fun _ => rfl

end Storage

end Irrev.Bridge.Ach.Chain
