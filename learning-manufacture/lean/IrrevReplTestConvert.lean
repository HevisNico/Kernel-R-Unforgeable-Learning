import IrrevReplTestAsym

/-!
# An operational interpretation of the arrow: conversion to and from `B_u`

Note "What does the graph decide?", page 11, "An operational interpretation of the arrow".
A binary experiment is a pair of laws `(F, Q)`; the unit of size `u ≥ 0` is
`B_u = (δ_1, 2^{-u} δ_1 + (1 - 2^{-u}) δ_0)` (`unitFst`, `unitSnd u`, laws on `Bool` with
`true = 1`). Channels are stochastic kernels (`IsKernel`), applied with `pushLaw`.

Generic finite statements
* `formation`: if `F' ≤ 2^u Q` pointwise (`u > 0`), the channel `K 1 = F'`,
  `K 0 = (Q - 2^{-u} F') / (1 - 2^{-u})` is stochastic and maps `B_u` exactly to `(F', Q)`.
* `pushLaw_indKernel`: the indicator of `A` maps `N` to `Bern(N(A))`.
* `pushLaw_flipKernel`, `exists_flip_param`: flipping zeros to ones with probability `r` maps
  `Bern(q)` to `Bern(q + (1 - q) r)`, and any size `t ∈ [q, 1]` is reached exactly.

With the event `A` of Theorem 4 (radius `η = n √e`, `meanDev ≤ e n`)
* `extraction_of_theorem4`: for every size `u' ∈ [0, d_w - η T]` some channel maps `Q_w`
  exactly to `2^{-u'} δ_1 + (1 - 2^{-u'}) δ_0` and `F` to `Bern(f)` with `f ≥ 1 - √e`.
* `extraction_converse`: every channel mapping `Q_w` exactly to the second law of `B_{u'}` and
  `F` to a law with mass at least `κ ≥ 2 √e` on `1` has `u' ≤ d_w + η T + log₂(2 / κ)`.
* `formation_of_theorem4`: `F' = F(· | A)` satisfies `F' ≤ 2^u Q_w` with
  `u = d_w + η T - log₂ F(A) ≥ 0` and `∑ |F - F'| = 2 F(Aᶜ) ≤ 2 √e`; for `u > 0`, `formation`
  applies.
* `formation_converse`: every channel mapping `B_u` to `(F'', Q_w)` with
  `∑ |F'' - F| ≤ δ < F(A)` has `u ≥ d_w - η T + log₂(F(A) - δ)`: formation below the
  extraction rate is impossible.
-/

noncomputable section

namespace Irrev.Repl.Test

open Finset Irrev Irrev.Positive

/-! ## Binary experiments and channels -/

section Experiments

/-- A stochastic kernel between finite types. -/
def IsKernel {α β : Type*} [Fintype β] (K : α → β → ℝ) : Prop :=
  (∀ a b, 0 ≤ K a b) ∧ ∀ a, ∑ b, K a b = 1

/-- The law of the output of the channel `K` on an input of law `μ`. -/
def pushLaw {α β : Type*} [Fintype α] (μ : α → ℝ) (K : α → β → ℝ) (b : β) : ℝ :=
  ∑ a, μ a * K a b

/-- The composition of two channels. -/
def compKernel {α β γ : Type*} [Fintype β] (K : α → β → ℝ) (L : β → γ → ℝ) (a : α) (c : γ) :
    ℝ :=
  ∑ b, K a b * L b c

/-- The two-point law with mass `q` on `1 = true`. -/
def bern (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

/-- The first law `δ_1` of `B_u`. -/
def unitFst : Bool → ℝ := bern 1

/-- The second law `2^{-u} δ_1 + (1 - 2^{-u}) δ_0` of `B_u`. -/
def unitSnd (u : ℝ) : Bool → ℝ := bern ((2 : ℝ) ^ (-u))

theorem pushLaw_comp {α β γ : Type*} [Fintype α] [Fintype β] (μ : α → ℝ) (K : α → β → ℝ)
    (L : β → γ → ℝ) : pushLaw μ (compKernel K L) = pushLaw (pushLaw μ K) L := by
  funext c
  unfold pushLaw compKernel
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

theorem isKernel_comp {α β γ : Type*} [Fintype β] [Fintype γ] {K : α → β → ℝ}
    {L : β → γ → ℝ} (hK : IsKernel K) (hL : IsKernel L) : IsKernel (compKernel K L) := by
  refine ⟨fun a c => sum_nonneg fun b _ => mul_nonneg (hK.1 a b) (hL.1 b c), fun a => ?_⟩
  unfold compKernel
  rw [sum_comm]
  simp only [← mul_sum, hL.2, mul_one, hK.2]

theorem sum_bern (q : ℝ) : ∑ b, bern q b = 1 := by
  simp [bern]

theorem two_rpow_neg_lt_one {u : ℝ} (hu : 0 < u) : (2 : ℝ) ^ (-u) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hu)

variable {Ω : Type*} [Fintype Ω]

/-- The formation channel `K 1 = F'`, `K 0 = (Q - 2^{-u} F') / (1 - 2^{-u})`. -/
def formKernel (F' Q : Ω → ℝ) (u : ℝ) (b : Bool) (ω : Ω) : ℝ :=
  if b then F' ω else (Q ω - (2 : ℝ) ^ (-u) * F' ω) / (1 - (2 : ℝ) ^ (-u))

/-- **Formation (finite)**: if `F' ≤ 2^u Q` pointwise with `u > 0`, the formation channel is
stochastic and maps `B_u` exactly to `(F', Q)`. -/
theorem formation {F' Q : Ω → ℝ} {u : ℝ} (hF'0 : ∀ ω, 0 ≤ F' ω) (hF'1 : ∑ ω, F' ω = 1)
    (hQ1 : ∑ ω, Q ω = 1) (hu : 0 < u) (h : ∀ ω, F' ω ≤ (2 : ℝ) ^ u * Q ω) :
    IsKernel (formKernel F' Q u) ∧ pushLaw unitFst (formKernel F' Q u) = F' ∧
      pushLaw (unitSnd u) (formKernel F' Q u) = Q := by
  set c : ℝ := (2 : ℝ) ^ (-u) with hc_def
  have hc1 : c < 1 := two_rpow_neg_lt_one hu
  have hcu : c * (2 : ℝ) ^ u = 1 := by
    rw [hc_def, Real.rpow_neg (by norm_num), inv_mul_cancel₀ (two_rpow_pos u).ne']
  have hcF : ∀ ω, c * F' ω ≤ Q ω := fun ω => by
    have := mul_le_mul_of_nonneg_left (h ω) (two_rpow_pos (-u)).le
    rwa [← mul_assoc, hcu, one_mul] at this
  have h1c : (1 - c) ≠ 0 := (sub_pos.2 hc1).ne'
  refine ⟨⟨fun b ω => ?_, fun b => ?_⟩, ?_, ?_⟩
  · cases b
    · exact div_nonneg (sub_nonneg.2 (hcF ω)) (sub_pos.2 hc1).le
    · exact hF'0 ω
  · cases b
    · simp only [formKernel, Bool.false_eq_true, ↓reduceIte]
      rw [← sum_div, sum_sub_distrib, ← mul_sum, hQ1, hF'1, mul_one, div_self h1c]
    · simpa [formKernel] using hF'1
  · funext ω
    simp [pushLaw, unitFst, bern, formKernel]
  · funext ω
    simp only [pushLaw, unitSnd, bern, formKernel, Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true]
    rw [← hc_def]
    field_simp
    ring

variable [DecidableEq Ω]

/-- The indicator channel of an event `A`. -/
def indKernel (A : Finset Ω) (ω : Ω) (b : Bool) : ℝ := if decide (ω ∈ A) = b then 1 else 0

omit [Fintype Ω] in
theorem isKernel_indKernel (A : Finset Ω) : IsKernel (indKernel A) := by
  refine ⟨fun ω b => by unfold indKernel; split_ifs <;> norm_num, fun ω => ?_⟩
  by_cases h : ω ∈ A <;> simp [indKernel, h]

/-- **Extraction (finite)**: the indicator of `A` maps `N` to `Bern(N(A))`. -/
theorem pushLaw_indKernel (N : Ω → ℝ) (hN1 : ∑ ω, N ω = 1) (A : Finset Ω) :
    pushLaw N (indKernel A) = bern (∑ ω ∈ A, N ω) := by
  funext b
  have hs := sum_add_sum_compl A N
  cases b
  · simp only [pushLaw, indKernel, bern, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
      mul_ite, mul_one, mul_zero]
    rw [← sum_filter, ← compl_filter, filter_mem_eq_inter, univ_inter]
    linarith
  · simp only [pushLaw, indKernel, bern, ↓reduceIte, decide_eq_true_eq, mul_ite, mul_one,
      mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- The channel that keeps `1` and turns `0` into `1` with probability `r`. -/
def flipKernel (r : ℝ) (a : Bool) : Bool → ℝ := if a then bern 1 else bern r

theorem isKernel_flipKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : IsKernel (flipKernel r) := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · cases a <;> cases b <;> simp [flipKernel, bern] <;> linarith
  · cases a <;> simp only [flipKernel, Bool.false_eq_true, ↓reduceIte] <;> exact sum_bern _

theorem pushLaw_flipKernel (q r : ℝ) :
    pushLaw (bern q) (flipKernel r) = bern (q + (1 - q) * r) := by
  funext b
  cases b <;> simp [pushLaw, flipKernel, bern]
  ring

/-- Any smaller size is reached exactly: for `0 ≤ q ≤ t ≤ 1` some `r ∈ [0, 1]` has
`q + (1 - q) r = t`. -/
theorem exists_flip_param {q t : ℝ} (hqt : q ≤ t) (ht1 : t ≤ 1) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ q + (1 - q) * r = t := by
  rcases (hqt.trans ht1).lt_or_eq with hq | hq
  · refine ⟨(t - q) / (1 - q), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith), ?_⟩
    field_simp
    ring
  · exact ⟨1, zero_le_one, le_rfl, by rw [hq] at hqt ⊢; linarith⟩

end Experiments

/-! ## Conversions from Theorem 4 -/

section Theorem4

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Config V → Config V → ℝ}
  {π : Config V → ℝ}

/-- **Extraction**: for every size `u' ∈ [0, d_w - η T]` (`η = n √e`), the indicator of `A`
followed by a flip maps `Q_w` exactly to the second law of `B_{u'}` and `F` to `Bern(f)` with
`f ≥ 1 - √e` (first error at most `√e`). -/
theorem extraction_of_theorem4 (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e : ℝ} (he0 : 0 ≤ e)
    (hdev : meanDev P π ≤ e * Fintype.card V) (w : Fin T → Step) {u' : ℝ} (hu'0 : 0 ≤ u')
    (hu' : u' ≤ patternExp P π w - Fintype.card V * √e * T) :
    ∃ G : Path V T → Bool → ℝ, IsKernel G ∧ pushLaw (patternLaw P π w) G = unitSnd u' ∧
      ∃ f, pushLaw (pathLaw P π T) G = bern f ∧ 1 - √e ≤ f := by
  set A := acceptAt P π T e
  set qA := ∑ ω ∈ A, patternLaw P π w ω
  set fA := ∑ ω ∈ A, pathLaw P π T ω
  have hq : qA ≤ (2 : ℝ) ^ (-u') :=
    (patternMass_bounds hπ hP (Fintype.card V * √e) w).2.2.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have ht1 : (2 : ℝ) ^ (-u') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  obtain ⟨r, hr0, hr1, hr⟩ := exists_flip_param hq ht1
  refine ⟨compKernel (indKernel A) (flipKernel r),
    isKernel_comp (isKernel_indKernel A) (isKernel_flipKernel hr0 hr1), ?_,
    fA + (1 - fA) * r, ?_, ?_⟩
  · rw [pushLaw_comp, pushLaw_indKernel _ (sum_patternLaw hπ hP hsum T w), pushLaw_flipKernel,
      hr]
    rfl
  · rw [pushLaw_comp, pushLaw_indKernel _ (sum_pathLaw hπ T), pushLaw_flipKernel]
  · have h1 := one_sub_sqrt_le_fwdMass hπ hP hsum T he0 hdev
    have h2 := fwdMass_le_one hπ hP T e
    have : 0 ≤ (1 - fA) * r := mul_nonneg (by unfold fwdMass at h2; linarith) hr0
    unfold fwdMass at h1
    linarith

/-- **Extraction converse**: a channel mapping `Q_w` exactly to the second law of `B_{u'}` and
`F` to a law with mass at least `κ ≥ 2 √e` on `1` has `u' ≤ d_w + η T - log₂(κ / 2)`. -/
theorem extraction_converse (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e κ : ℝ} (he0 : 0 ≤ e)
    (hdev : meanDev P π ≤ e * Fintype.card V) (hκ : 0 < κ) (hκe : √e ≤ κ / 2)
    (w : Fin T → Step) {G : Path V T → Bool → ℝ} (hG : IsKernel G) {u' : ℝ}
    (hQ : pushLaw (patternLaw P π w) G = unitSnd u')
    (hF : κ ≤ pushLaw (pathLaw P π T) G true) :
    u' ≤ patternExp P π w + Fintype.card V * √e * T + -Real.logb 2 (κ / 2) := by
  have hφ1 : ∀ ω, G ω true ≤ 1 := fun ω => by
    have := hG.2 ω
    rw [Fintype.sum_bool] at this
    linarith [hG.1 ω false]
  have hrej := (mass_reject_le_sqrt hπ hP hsum T he0 hdev).trans hκe
  have hl := patternTest_lower hπ hP (fun ω => G ω true) (fun ω => hG.1 ω true) hφ1 hF hrej w
  have hQt : ∑ ω, patternLaw P π w ω * G ω true = (2 : ℝ) ^ (-u') := by
    have := congrFun hQ true
    simpa [pushLaw, unitSnd, bern] using this
  rw [hQt] at hl
  have := neg_logb_le_of_lower hκ hl
  rw [Real.logb_rpow two_pos (by norm_num), neg_neg] at this
  unfold acceptAt at *
  linarith

/-- The forward law conditioned on `A`. -/
def condFwd (P : Config V → Config V → ℝ) (π : Config V → ℝ) (T : ℕ) (e : ℝ) (ω : Path V T) :
    ℝ :=
  if ω ∈ acceptAt P π T e then pathLaw P π T ω / fwdMass P π T e else 0

/-- **Formation**: `F' = F(· | A)` is a law with `F' ≤ 2^u Q_w` pointwise for
`u = d_w + η T - log₂ F(A) ≥ 0`, and `∑ |F - F'| = 2 F(Aᶜ) ≤ 2 √e`. For `u > 0`,
`formation` gives a channel mapping `B_u` exactly to `(F', Q_w)`. -/
theorem formation_of_theorem4 (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (hdev : meanDev P π ≤ e * Fintype.card V) (w : Fin T → Step) :
    let u := patternExp P π w + Fintype.card V * √e * T - Real.logb 2 (fwdMass P π T e)
    (∀ ω, 0 ≤ condFwd P π T e ω) ∧ ∑ ω, condFwd P π T e ω = 1 ∧
      (∀ ω, condFwd P π T e ω ≤ (2 : ℝ) ^ u * patternLaw P π w ω) ∧ 0 ≤ u ∧
      ∑ ω, |pathLaw P π T ω - condFwd P π T e ω| =
        2 * ∑ ω ∈ (acceptAt P π T e)ᶜ, pathLaw P π T ω ∧
      ∑ ω, |pathLaw P π T ω - condFwd P π T e ω| ≤ 2 * √e := by
  intro u
  set A := acceptAt P π T e
  set fA := fwdMass P π T e
  have hπp := stationary_pos hπ hP
  have hfA : 0 < fA := fwdMass_pos hπ hP hsum T he0 he1 hdev
  have hfA1 : fA ≤ 1 := fwdMass_le_one hπ hP T e
  have hF : ∀ ω, 0 < pathLaw P π T ω := pathLaw_pos hπp hP
  have hnn : ∀ ω, 0 ≤ condFwd P π T e ω := fun ω => by
    unfold condFwd; split_ifs
    · exact div_nonneg (hF ω).le hfA.le
    · exact le_rfl
  have hsum1 : ∑ ω, condFwd P π T e ω = 1 := by
    unfold condFwd
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
    exact div_self hfA.ne'
  have hpt : ∀ ω, condFwd P π T e ω ≤ (2 : ℝ) ^ u * patternLaw P π w ω := fun ω => by
    unfold condFwd
    split_ifs with hω
    · have hb := (patternLaw_bounds hπp hP w hω).1
      have hu : (2 : ℝ) ^ u = (2 : ℝ) ^ (patternExp P π w + Fintype.card V * √e * T) / fA := by
        rw [show u = (patternExp P π w + Fintype.card V * √e * T) - Real.logb 2 fA from rfl,
          Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hfA]
      rw [hu, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hfA]
      have hneg : (2 : ℝ) ^ (patternExp P π w + Fintype.card V * √e * T) *
          (2 : ℝ) ^ (-(patternExp P π w + Fintype.card V * √e * T)) = 1 := by
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      calc pathLaw P π T ω = (2 : ℝ) ^ (patternExp P π w + Fintype.card V * √e * T) *
            ((2 : ℝ) ^ (-(patternExp P π w + Fintype.card V * √e * T)) * pathLaw P π T ω) := by
            rw [← mul_assoc, hneg, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hb)
            (two_rpow_pos _).le
    · exact mul_nonneg (two_rpow_pos _).le (patternLaw_nonneg hπ hP w ω)
  have hu0 : 0 ≤ u := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ u := by
      calc (1 : ℝ) = ∑ ω, condFwd P π T e ω := hsum1.symm
        _ ≤ ∑ ω, (2 : ℝ) ^ u * patternLaw P π w ω := sum_le_sum fun ω _ => hpt ω
        _ = (2 : ℝ) ^ u := by rw [← mul_sum, sum_patternLaw hπ hP hsum T w, mul_one]
    by_contra hneg
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (lt_of_not_ge hneg)
    linarith
  have hl1 : ∑ ω, |pathLaw P π T ω - condFwd P π T e ω| =
      2 * ∑ ω ∈ Aᶜ, pathLaw P π T ω := by
    rw [← sum_add_sum_compl A]
    have hin : ∑ ω ∈ A, |pathLaw P π T ω - condFwd P π T e ω| = 1 - fA := by
      have : ∀ ω ∈ A, |pathLaw P π T ω - condFwd P π T e ω| =
          pathLaw P π T ω * (1 / fA - 1) := fun ω hω => by
        unfold condFwd
        rw [ite_eq_left hω, abs_of_nonpos]
        · ring
        · rw [sub_nonpos]
          exact le_div_self (hF ω).le hfA hfA1
      rw [sum_congr rfl this, ← sum_mul]
      change fA * (1 / fA - 1) = 1 - fA
      field_simp
    have hout : ∑ ω ∈ Aᶜ, |pathLaw P π T ω - condFwd P π T e ω| =
        ∑ ω ∈ Aᶜ, pathLaw P π T ω := sum_congr rfl fun ω hω => by
      unfold condFwd
      rw [ite_eq_right (mem_compl.1 hω), sub_zero, abs_of_pos (hF ω)]
    rw [hin, hout]
    have := mass_accept_add_reject (P := P) T (Fintype.card V * √e) hπ
    change fA + ∑ ω ∈ Aᶜ, pathLaw P π T ω = 1 at this
    linarith
  refine ⟨hnn, hsum1, hpt, hu0, hl1, ?_⟩
  rw [hl1]
  linarith [mass_reject_le_sqrt hπ hP hsum T he0 hdev]

/-- **Formation converse**: a channel `K` mapping `B_u` (`u ≥ 0`) to `(F'', Q_w)`, with
`∑ |F'' - F| ≤ δ < F(A)`, needs `u ≥ d_w - η T + log₂(F(A) - δ)`. -/
theorem formation_converse (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) (T : ℕ) {e δ u : ℝ}
    (w : Fin T → Step) {K : Bool → Path V T → ℝ} (hK : IsKernel K) (hu : 0 ≤ u)
    (hQ : pushLaw (unitSnd u) K = patternLaw P π w)
    (hδ : ∑ ω, |K true ω - pathLaw P π T ω| ≤ δ) (hδA : δ < fwdMass P π T e) :
    patternExp P π w - Fintype.card V * √e * T + Real.logb 2 (fwdMass P π T e - δ) ≤ u := by
  set A := acceptAt P π T e
  set c : ℝ := (2 : ℝ) ^ (-u) with hc_def
  have hc0 : 0 < c := two_rpow_pos _
  have hc1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hpt : ∀ ω, c * K true ω ≤ patternLaw P π w ω := fun ω => by
    rw [← congrFun hQ ω]
    simp only [pushLaw, unitSnd, bern, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← hc_def]
    linarith [mul_nonneg (sub_nonneg.2 hc1) (hK.1 false ω)]
  have hKA : fwdMass P π T e - δ ≤ ∑ ω ∈ A, K true ω := by
    have h1 : ∑ ω ∈ A, (pathLaw P π T ω - K true ω) ≤ δ :=
      (sum_le_sum fun ω _ => le_abs_self _).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ A) fun ω _ _ => abs_nonneg _).trans
          (by simpa only [abs_sub_comm] using hδ))
    rw [sum_sub_distrib] at h1
    unfold fwdMass
    linarith
  have hup := (patternMass_bounds hπ hP (Fintype.card V * √e) w).2.2
  have hchain : c * (fwdMass P π T e - δ) ≤
      (2 : ℝ) ^ (-(patternExp P π w - Fintype.card V * √e * T)) :=
    calc c * (fwdMass P π T e - δ) ≤ c * ∑ ω ∈ A, K true ω :=
          mul_le_mul_of_nonneg_left hKA hc0.le
      _ = ∑ ω ∈ A, c * K true ω := mul_sum _ _ _
      _ ≤ ∑ ω ∈ A, patternLaw P π w ω := sum_le_sum fun ω _ => hpt ω
      _ ≤ _ := hup
  have hpos : 0 < fwdMass P π T e - δ := sub_pos.2 hδA
  have := Real.logb_le_logb_of_le one_lt_two (mul_pos hc0 hpos) hchain
  rw [Real.logb_mul hc0.ne' hpos.ne', hc_def, Real.logb_rpow two_pos (by norm_num),
    Real.logb_rpow two_pos (by norm_num)] at this
  linarith

end Theorem4

end Irrev.Repl.Test
