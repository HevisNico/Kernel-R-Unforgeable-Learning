import IrrevShareModel
import IrrevShareMomentLemma

/-!
# Prediction with a small signal alphabet: Proposition 13

"When does shared randomness change what a graph can hide?", section "Prediction with a small
signal alphabet":

> **Proposition 13.** Suppose the sole constraint on `S` is `|supp S| ≤ m(k)`, with
> `m(k) = o(k)`. With exact panels, `P_α = θ C_α` for every `0 < α ≤ ∞`.
>
> *Proof.* For sufficiently large `k`, take `K = ⌊k/(2m-1)⌋` in Section "What the panels still
> determine", without merging. Fix `x`. Any union `F` of at most `2m-1` removed blocks has size
> at most `k`. Its panel gives the joint law of their interior outputs given `X_F = x_F`. This
> event has positive probability. The law is unchanged on conditioning on all of `X = x`, since
> these outputs use only inputs in `F` and fresh randomness. [...] Varying the target words
> therefore identifies `P_{x,I}`.
>
> *Prediction.* Use `P_{x,I} ⊗ U_M`. By the conditional bound in Lemma 4 and (cut), the cost per
> site is at most `C_α (s_{a,K}(G) + 2 v_R a)`.

Here, for a shared system `P = ∑_s w_s P_s` (`IsSharedSystem`, components of model (1)):
given `X = x` and `S = s` the interiors of the removed blocks are independent
(`Upper.outProb_biUnion`), so the joint law of the interior outputs on any union of removed
blocks is the mixture, with the weights `w`, of the products of the component interior laws
(`cylMass_biUnion_mix`). Its value at a word is `Δ`-shaped (`momentGap`), the tests being the
blocks with their target words. On unions of at most `2m - 1` blocks it is read from one panel
(`cylMass_eq_of_localData`), so by the moment lemma (`mixture_tests_eq`) two systems with the same
panels have the same `P_{x,I}` (`cylMass_keptInterior_eq`).

The conditional bound of Lemma 4 (the law on `M` given `x` and `Y_I` is a mixture of translates of
independent flips) is used in the form of the repository: every component has the two-sided
noise floor `p` (`NoiseBound`), which is linear in the kernel, so the mixture has it
(`noiseBound_mix`), and the chain bounds of `IrrevCapUpperChain` give
`D_α(P_x ‖ P_{x,I} ⊗ U_M) ≤ |M| C_α` for every order (`keptPred_spec`, `keptPred_renyiDiv_le`).

## Definitions
* `keptPred P I`: `Q_x(y) = P_x(y_I) 2^{-|Iᶜ|}`, i.e. `P_{x,I} ⊗ U_M`.
* `sharedPredictor G R p m k c S`: the predictor of Proposition 13, a function of the panel data:
  `P_{x,I} ⊗ U_M` for the joint law `P_{x,I}` of any shared system with these panels.

## Main results
* `cylMass_biUnion_mix`: `P_x(y_{I_A}) = ∑_s w_s ∏_{j ∈ A} P^s_x(y_{I_j})`.
* `cylMass_eq_of_localData`: on a union of at most `k` sites of removed blocks, the joint law of
  the interior outputs is the same for two shared systems with the same panels at width `k`.
* `cylMass_keptInterior_eq`: **the panels determine `P_{x,I}`**: with blocks of at most `K`
  sites, `(2m-1) K ≤ k`, and at most `m` signal values, two shared systems with the same panels
  at width `k` have the same joint law of all interior outputs.
* `keptPred_renyiDiv_le`: `D_α(P_x ‖ P_{x,I} ⊗ U_M) ≤ |M| C_α`, every order, every shared system.
* `predSh_le_support`: **Proposition 13, finite form**: for `m ≥ 1`, `k ≥ 2m - 1` and
  `K = ⌊k/(2m-1)⌋`,
  `P_{α,R,k}(G) ≤ C_α (s_{a,K}(G) + 2 (D+1)^R a)` under the budget `|supp S| ≤ m`, for every order
  `0 < α ≤ ∞` (the same form as `predRK_le_upper` for model (1), with `K` in place of `k`).
-/

noncomputable section

namespace Irrev.Share.Moment

open Finset Irrev Irrev.Positive Irrev.Cap
open scoped ENNReal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ} {p : ℝ}

/-! ## Mixtures of kernels -/

section Mix

variable {N : ℕ} {P : Config V → Config V → ℝ}

/-- Marginals of a mixture of kernels are the mixtures of the marginals. -/
theorem cylMass_mix (w : Fin N → ℝ) (Pc : Fin N → Config V → Config V → ℝ)
    (hP : ∀ x y, P x y = ∑ s, w s * Pc s x y) (x : Config V) (C : Finset V) (y : Config V) :
    cylMass P x C y = ∑ s, w s * cylMass (Pc s) x C y := by
  unfold cylMass
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y' _ => ?_
  split_ifs
  · exact hP x y'
  · simp

omit [Fintype V] in
/-- The noise floor (2) is linear in the kernel: a mixture of kernels with the floor `η` has it. -/
theorem noiseBound_mix {η : ℝ} (w : Fin N → ℝ) (Pc : Fin N → Config V → Config V → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hc : ∀ s, NoiseBound η (Pc s))
    (hP : ∀ x y, P x y = ∑ s, w s * Pc s x y) : NoiseBound η P := by
  intro x y v
  rw [hP, hP, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun s _ => ?_
  calc η * (w s * Pc s x y + w s * Pc s x (flipAt y v)) =
      w s * (η * (Pc s x y + Pc s x (flipAt y v))) := by ring
    _ ≤ w s * Pc s x y := mul_le_mul_of_nonneg_left (hc s x y v) (hw s)

/-- The components of a shared system, as local dynamics of model (1) with the noise floor `p`. -/
theorem shared_spec {B : SignalBudget} {π : Config V → ℝ}
    (h : IsSharedSystem G R p B P π) (hp : p ≤ 1 / 2) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (T : Fin N → LocalDynamics G R), IsLaw w ∧ B N w ∧
      (∀ x y, P x y = ∑ s, w s * (T s).kernel x y) ∧ (∀ s, NoiseBound p (T s).kernel) ∧
      IsStationary P π := by
  obtain ⟨N, w, Pc, hw, hB, hc, hP, hst⟩ := h
  choose S h0 h1 hS using hc
  refine ⟨N, w, fun s => Upper.flipDyn (S s) p (h0 s) (h1 s), hw, hB, fun x y => ?_,
    fun s => Upper.noiseBound_flipDyn (S s) (h0 s) (h1 s) hp, hst⟩
  rw [hP]
  simp only [hS]

/-- The stationary law of a shared system. -/
theorem shared_stationary {B : SignalBudget} {π : Config V → ℝ}
    (h : IsSharedSystem G R p B P π) : IsStationary P π := by
  obtain ⟨-, -, -, -, -, -, -, hst⟩ := h
  exact hst

/-- A shared system has the noise floor `p`. -/
theorem shared_noiseBound {B : SignalBudget} {π : Config V → ℝ}
    (h : IsSharedSystem G R p B P π) (hp : p ≤ 1 / 2) : NoiseBound p P := by
  obtain ⟨N, w, T, hw, -, hP, hη, -⟩ := shared_spec h hp
  exact noiseBound_mix w _ hw.nonneg hη hP

end Mix

/-! ## The interior law of a union of blocks -/

section Interior

variable {N : ℕ} {P : Config V → Config V → ℝ} (w : Fin N → ℝ) (T : Fin N → LocalDynamics G R)
  (c : V → V)

/-- **A mixture of products.** Given `X = x`, the joint law of the outputs on the interiors of the
blocks with labels in `A` is the mixture, with the signal law, of the products of the interior
laws of the components: `P_x(y_{I_A}) = ∑_s w_s ∏_{j ∈ A} P^s_x(y_{I_j})`. -/
theorem cylMass_biUnion_mix (hP : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (A : Finset V)
    (x y : Config V) :
    cylMass P x (A.biUnion (interior G R c)) y =
      momentGap w (fun i s => outProb (T s) x (interior G R c i) y) A := by
  rw [cylMass_mix w _ hP]
  unfold momentGap
  simp only [cylMass_kernel, Upper.outProb_biUnion]

/-- The interior outputs of the blocks of `A` depend on the input only on these blocks. -/
theorem cylMass_biUnion_congr (hP : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (A : Finset V)
    {x x' : Config V} (hx : Agree (A.biUnion (block c)) x' x) (y : Config V) :
    cylMass P x' (A.biUnion (interior G R c)) y = cylMass P x (A.biUnion (interior G R c)) y := by
  rw [cylMass_biUnion_mix w T c hP, cylMass_biUnion_mix w T c hP]
  unfold momentGap
  refine sum_congr rfl fun s _ => congrArg _ (prod_congr rfl fun i hi => ?_)
  exact outProb_interior_congr (T s) c i (hx.mono (subset_biUnion_of_mem _ hi)) y

end Interior

/-! ## Reading the interior law from one panel -/

/-- The conditional law of `Y_I` given `X_F = x_F`, read from the panel of `F ⊇ I`, is the law of
`Y_I` given the whole input, as soon as the latter depends on the input only through `x_F`. -/
theorem condOfPanel_panel_of_local {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1)
    {F I : Finset V} (hI : I ⊆ F) (x y : Config V)
    (hloc : ∀ x', Agree F x' x → cylMass P x' I y = cylMass P x I y) :
    condOfPanel (panel (jointLaw P π) F) F I x y = cylMass P x I y := by
  unfold condOfPanel panelProb
  rw [expectLocal_panel _ _ (patternInd_local subset_rfl hI x y),
    expectLocal_panel _ _ (patternInd_local subset_rfl (empty_subset _) x y),
    sum_pattern_jointLaw, sum_pattern_jointLaw]
  have num : (∑ x', if Agree F x' x then π x' * cylMass P x' I y else 0) =
      cylMass P x I y * ∑ x', if Agree F x' x then π x' else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun x' _ => ?_
    split_ifs with h
    · rw [hloc x' h]
      ring
    · simp
  have den : (∑ x', if Agree F x' x then π x' * cylMass P x' ∅ y else 0) =
      ∑ x', if Agree F x' x then π x' else 0 := by
    refine sum_congr rfl fun x' _ => ?_
    rw [cylMass_empty, hsum, mul_one]
  have hpos : 0 < ∑ x', if Agree F x' x then π x' else 0 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x' =>
      if Agree F x' x then π x' else 0) (fun x' _ => ?_) (mem_univ x))
    · simp only [Agree.refl, ite_true]
      exact stationary_pos hπ hP x
    · split_ifs
      · exact hπ.isLaw.nonneg x'
      · exact le_rfl
  rw [num, den, mul_div_assoc, div_self hpos.ne', mul_one]

section Identify

variable [DecidableRel G.Adj] {m K k : ℕ} {a : ℝ} {c : V → V} {Srem : Finset V}
  {P₁ P₂ : Config V → Config V → ℝ} {π₁ π₂ : Config V → ℝ}

/-- A union of at most `2m - 1` removed blocks of at most `K` sites has at most `k` sites. -/
theorem card_biUnion_block_le (hK : (2 * m - 1) * K ≤ k) (hrem : Upper.IsRemoval G a K c Srem)
    {A : Finset V} (hA : A ⊆ Upper.smallLabels c Srem) (hAm : #A ≤ 2 * m - 1) :
    #(A.biUnion (block c)) ≤ k := by
  calc #(A.biUnion (block c)) ≤ ∑ i ∈ A, #(block c i) := card_biUnion_le
    _ ≤ ∑ _i ∈ A, K := sum_le_sum fun i hi => Upper.card_block_small hrem (hA hi)
    _ = #A * K := by rw [sum_const, smul_eq_mul]
    _ ≤ (2 * m - 1) * K := Nat.mul_le_mul_right K hAm
    _ ≤ k := hK

/-- **One panel per small group.** On the interiors of at most `2m - 1` removed blocks, two
shared systems with the same panels at width `k` have the same joint law of the outputs given
`X = x` (read from the panel of the union of the blocks, positive by full support). -/
theorem cylMass_eq_of_localData {B₁ B₂ : SignalBudget} (hK : (2 * m - 1) * K ≤ k)
    (hrem : Upper.IsRemoval G a K c Srem) (hp0 : 0 < p) (hp1 : p < 1)
    (h₁ : IsSharedSystem G R p B₁ P₁ π₁) (h₂ : IsSharedSystem G R p B₂ P₂ π₂)
    (heq : localData k P₁ π₁ = localData k P₂ π₂) {A : Finset V}
    (hA : A ⊆ Upper.smallLabels c Srem) (hAm : #A ≤ 2 * m - 1) (x y : Config V) :
    cylMass P₁ x (A.biUnion (interior G R c)) y = cylMass P₂ x (A.biUnion (interior G R c)) y := by
  have hF := card_biUnion_block_le hK hrem hA hAm
  have hI : A.biUnion (interior G R c) ⊆ A.biUnion (block c) :=
    biUnion_mono fun i _ => interior_subset_block i
  -- the law read from the panel of `F = ⋃_{j ∈ A} F_j`, for either system
  have read : ∀ {B : SignalBudget} {P : Config V → Config V → ℝ} {π : Config V → ℝ},
      IsSharedSystem G R p B P π →
        condOfPanel (localData k P π (A.biUnion (block c))) (A.biUnion (block c))
          (A.biUnion (interior G R c)) x y = cylMass P x (A.biUnion (interior G R c)) y := by
    intro B P π h
    have hloc : ∀ x', Agree (A.biUnion (block c)) x' x →
        cylMass P x' (A.biUnion (interior G R c)) y =
          cylMass P x (A.biUnion (interior G R c)) y := by
      intro x' hx
      obtain ⟨N, w, Pc, -, -, hc, hP, -⟩ := h
      choose S h0 h1 hS using hc
      have hP' : ∀ x y, P x y = ∑ s, w s * (Upper.flipDyn (S s) p (h0 s) (h1 s)).kernel x y := by
        intro x y
        rw [hP]
        simp only [hS]
      exact cylMass_biUnion_congr w _ c hP' A hx y
    have hlocal : localData k P π (A.biUnion (block c)) =
        panel (jointLaw P π) (A.biUnion (block c)) := by
      funext x y
      simp [localData, hF]
    rw [hlocal]
    exact condOfPanel_panel_of_local (shared_stationary h) (h.pos hp0 hp1) h.row.2 hI x y hloc
  rw [← read h₁, ← read h₂, heq]

/-- **Proposition 13: the panels determine `P_{x,I}`.** Take the removal partition with blocks of
at most `K` sites, `(2m - 1) K ≤ k`. Two shared systems whose signals take at most `m` values and
whose panels at width `k` coincide have, for every input `x`, the same joint law `P_{x,I}` of the
outputs on all retained interiors `I = ⋃_j I_j`. -/
theorem cylMass_keptInterior_eq (hK : (2 * m - 1) * K ≤ k) (hrem : Upper.IsRemoval G a K c Srem)
    (hp0 : 0 < p) (hp : p < 1 / 2)
    (h₁ : IsSharedSystem G R p (supportBudget m) P₁ π₁)
    (h₂ : IsSharedSystem G R p (supportBudget m) P₂ π₂)
    (heq : localData k P₁ π₁ = localData k P₂ π₂) (x y : Config V) :
    cylMass P₁ x (Upper.keptInterior G R c Srem) y =
      cylMass P₂ x (Upper.keptInterior G R c Srem) y := by
  obtain ⟨N₁, w₁, T₁, -, hb₁, hP₁, -, -⟩ := shared_spec h₁ hp.le
  obtain ⟨N₂, w₂, T₂, -, hb₂, hP₂, -, -⟩ := shared_spec h₂ hp.le
  have hp1 : p < 1 := by linarith
  unfold Upper.keptInterior
  rw [cylMass_biUnion_mix w₁ T₁ c hP₁, cylMass_biUnion_mix w₂ T₂ c hP₂]
  refine mixture_tests_eq w₁ w₂ _ _ hb₁ hb₂ (fun A hA hAm => ?_) subset_rfl
  rw [← cylMass_biUnion_mix w₁ T₁ c hP₁, ← cylMass_biUnion_mix w₂ T₂ c hP₂]
  exact cylMass_eq_of_localData hK hrem hp0 hp1 h₁ h₂ heq hA hAm x y

end Identify

/-! ## The predictor `P_{x,I} ⊗ U_M` and the conditional bound of Lemma 4 -/

section Kept

/-- `Q_x(y) = P_x(y_I) 2^{-|Iᶜ|}`: the joint law of the outputs on `I` times the uniform law on
the other sites, `P_{x,I} ⊗ U_M` with `M = Iᶜ`. -/
def keptPred (P : Config V → Config V → ℝ) (I : Finset V) (x y : Config V) : ℝ :=
  ((2 : ℝ) ^ #Iᶜ)⁻¹ * cylMass P x I y

variable {P : Config V → Config V → ℝ}

/-- **The conditional bound of Lemma 4.** For a positive kernel with the noise floor `p`, the
predictor `P_{x,I} ⊗ U_M` is positive, normalized, and within `C_1 |M|`, `C_∞ |M|` and
`C_α |M|` of every row in the Rényi divergences of orders `1`, `∞` and `α ∈ (0,1) ∪ (1,∞)`. -/
theorem keptPred_spec (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1)
    (hη : NoiseBound p P) (hp0 : 0 < p) (hp : p ≤ 1 / 2) (I : Finset V) :
    (∀ x y, 0 < keptPred P I x y) ∧ (∀ x, ∑ y, keptPred P I x y = 1) ∧
      (∀ x, klDiv (P x) (keptPred P I x) ≤ Upper.capOne p * #Iᶜ) ∧
      (∀ x, Upper.maxDiv (P x) (keptPred P I x) ≤ Upper.capInf p * #Iᶜ) ∧
      (∀ α : ℝ, 0 < α → α ≠ 1 → ∀ x,
        Upper.renyiDiv α (P x) (keptPred P I x) ≤ Upper.capRenyi α p * #Iᶜ) := by
  set m := #Iᶜ with hm
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hcyl := Upper.cylMass_pos hP
  have hlogQ : ∀ x y, Real.logb 2 (P x y / keptPred P I x y) =
      Real.logb 2 (P x y / cylMass P x I y) + m := by
    intro x y
    unfold keptPred
    rw [← hm, Real.logb_div (hP x y).ne' (mul_pos (inv_pos.2 h2) (hcyl x I y)).ne',
      Real.logb_mul (inv_pos.2 h2).ne' (hcyl x I y).ne', Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_div (hP x y).ne' (hcyl x I y).ne']
    ring
  refine ⟨fun x y => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun α hα0 hα1 x => ?_⟩
  · unfold keptPred
    rw [← hm]
    exact mul_pos (inv_pos.2 h2) (hcyl x I y)
  · unfold keptPred
    rw [← mul_sum, Upper.sum_cylMass_eq hsum, ← hm, inv_mul_cancel₀ h2.ne']
  · -- order one
    unfold klDiv
    simp only [hlogQ, mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]
    have := (Upper.sum_logb_kernel_div_kept_bounds hP hsum hη hp0.le hp x I).2
    rw [← hm] at this
    unfold Upper.capOne
    linarith
  · -- order infinity
    rw [Upper.maxDiv_le_iff]
    intro y
    rw [hlogQ]
    have hle := Upper.cylMass_union_le hη (by linarith) x I (T := Iᶜ) disjoint_compl_right y
    rw [union_compl, cylMass_univ, ← hm] at hle
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (hP x y) hle
    rw [Real.logb_mul (pow_pos (by linarith) _).ne' (hcyl x I y).ne', Real.logb_pow] at hl
    rw [Real.logb_div (hP x y).ne' (hcyl x I y).ne']
    unfold Upper.capInf
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
    linarith
  · -- orders `α ∉ {1, ∞}`
    unfold Upper.renyiDiv Upper.capRenyi Upper.renyiEntBit
    have hpow : ∀ y, P x y ^ α * keptPred P I x y ^ (1 - α) =
        (2 : ℝ) ^ ((m : ℝ) * (α - 1)) *
          (cylMass P x univ y ^ α * cylMass P x I y ^ (1 - α)) := by
      intro y
      unfold keptPred
      rw [← hm, Real.mul_rpow (inv_pos.2 h2).le (hcyl x I y).le, cylMass_univ,
        ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [sum_congr rfl fun y _ => hpow y, ← mul_sum]
    set Gs := ∑ y, cylMass P x univ y ^ α * cylMass P x I y ^ (1 - α)
    have hGpos : 0 < Gs := sum_pos (fun y _ => mul_pos (Real.rpow_pos_of_pos (hcyl x univ y) _)
      (Real.rpow_pos_of_pos (hcyl x I y) _)) univ_nonempty
    have hKpos : 0 < p ^ α + (1 - p) ^ α :=
      add_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos (by linarith) _)
    rw [Real.logb_mul (by positivity) hGpos.ne', Real.logb_rpow (by norm_num) (by norm_num)]
    have hU : I ∪ Iᶜ = univ := union_compl I
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · -- `α < 1`
      have hb := Upper.le_renyiGap hP hsum hη hp0.le hp hα0.le hlt.le x I
        (disjoint_compl_right : Disjoint I Iᶜ)
      rw [hU, compl_univ, card_empty, pow_zero, one_mul, ← hm] at hb
      unfold Upper.renyiGap at hb
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hKpos _) hb
      rw [Real.logb_pow] at hl
      have hd : α - 1 < 0 := by linarith
      rw [div_le_iff_of_neg hd]
      have e : (1 - Real.logb 2 (p ^ α + (1 - p) ^ α) / (1 - α)) * ↑m * (α - 1) =
          (m : ℝ) * (α - 1) + m * Real.logb 2 (p ^ α + (1 - p) ^ α) := by
        field_simp
        ring
      rw [e]
      linarith
    · -- `α > 1`
      have hb := Upper.renyiGap_le hP hsum hη hp0.le hp hgt.le x I
        (disjoint_compl_right : Disjoint I Iᶜ)
      rw [hU, compl_univ, card_empty, pow_zero, one_mul, ← hm] at hb
      unfold Upper.renyiGap at hb
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) hGpos hb
      rw [Real.logb_pow] at hl
      have hd : 0 < α - 1 := by linarith
      rw [div_le_iff₀ hd]
      have e : (1 - Real.logb 2 (p ^ α + (1 - p) ^ α) / (1 - α)) * ↑m * (α - 1) =
          (m : ℝ) * (α - 1) + m * Real.logb 2 (p ^ α + (1 - p) ^ α) := by
        have : (1 : ℝ) - α ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      linarith

/-- **The conditional bound of Lemma 4, every order.** For a positive kernel with the noise floor
`p`, `D_α(P_x ‖ P_{x,I} ⊗ U_M) ≤ C_α |M|` for every `0 < α ≤ ∞`, and the predictor is a law. -/
theorem keptPred_renyiDiv_le (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1)
    (hη : NoiseBound p P) (hp0 : 0 < p) (hp : p ≤ 1 / 2) (I : Finset V) {α : ℝ≥0∞}
    (hα : α ≠ 0) (x : Config V) :
    IsLaw (keptPred P I x) ∧
      renyiDiv α (P x) (keptPred P I x) ≤ ENNReal.ofReal (capAlpha α p * #Iᶜ) := by
  obtain ⟨hpos, hnorm, hkl, hmax, hren⟩ := keptPred_spec hP hsum hη hp0 hp I
  have hlaw : IsLaw (P x) := ⟨fun y => (hP x y).le, hsum x⟩
  refine ⟨⟨fun y => (hpos x y).le, hnorm x⟩, ?_⟩
  rcases order_cases hα with rfl | rfl | ⟨b, hb0, hb1, rfl⟩ | ⟨b, hb1, rfl⟩
  · refine renyiDiv_top_le hlaw (hpos x) fun y => ?_
    have h := Upper.maxDiv_le_iff.1 (hmax x) y
    rw [capAlpha_top hp]
    unfold Upper.capInf at h
    linarith
  · rw [renyiDiv_one_eq_klDiv hlaw (hpos x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hkl x
    rw [capAlpha_one]
    unfold Upper.capOne at h
    rw [Upper.binEntBits_eq] at h
    linarith
  · rw [renyiDiv_ofReal_eq hlaw (hpos x) hb0 hb1.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hren b hb0 hb1.ne x
    rw [capAlpha_ofReal_eq hb0 hb1.ne]
    unfold Upper.capRenyi Upper.renyiEntBit Upper.renyiDiv at h
    linarith
  · rw [renyiDiv_ofReal_eq hlaw (hpos x) (by linarith) hb1.ne']
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hren b (by linarith) hb1.ne' x
    rw [capAlpha_ofReal_eq (by linarith) hb1.ne']
    unfold Upper.capRenyi Upper.renyiEntBit Upper.renyiDiv at h
    linarith

end Kept

/-! ## The predictor of Proposition 13 -/

section Predictor

variable (G R p) in
open Classical in
/-- The predictor of Proposition 13, a function of the panel data `D` alone: `P_{x,I} ⊗ U_M` for
the joint law `P_{x,I}` of the interior outputs of any shared system (at most `m` signal values)
with the panels `D` at width `k` (all such systems give the same `P_{x,I}`,
`cylMass_keptInterior_eq`); the uniform law if there is none. -/
def sharedPredictor (m k : ℕ) (c : V → V) (Srem : Finset V) (D : LocalData V)
    (x y : Config V) : ℝ :=
  if h : ∃ P π, IsSharedSystem G R p (supportBudget m) P π ∧ localData k P π = D then
    keptPred h.choose (Upper.keptInterior G R c Srem) x y
  else ((2 : ℝ) ^ Fintype.card V)⁻¹

variable [DecidableRel G.Adj] {m K k : ℕ} {a : ℝ} {c : V → V} {Srem : Finset V}

/-- On the panels of a shared system, the predictor of Proposition 13 is `P_{x,I} ⊗ U_M` of that
system. -/
theorem sharedPredictor_localData (hK : (2 * m - 1) * K ≤ k)
    (hrem : Upper.IsRemoval G a K c Srem) (hp0 : 0 < p) (hp : p < 1 / 2)
    {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : IsSharedSystem G R p (supportBudget m) P π) (x y : Config V) :
    sharedPredictor G R p m k c Srem (localData k P π) x y =
      keptPred P (Upper.keptInterior G R c Srem) x y := by
  have hex : ∃ P' π', IsSharedSystem G R p (supportBudget m) P' π' ∧
      localData k P' π' = localData k P π := ⟨P, π, h, rfl⟩
  unfold sharedPredictor
  rw [dite_eq_left hex]
  obtain ⟨π', h', heq⟩ := hex.choose_spec
  unfold keptPred
  rw [cylMass_keptInterior_eq hK hrem hp0 hp h' h heq x y]

/-- **Prediction with a small signal alphabet, every order.** With blocks of at most `K` sites,
`(2m - 1) K ≤ k`, the predictor of Proposition 13 is a law on the panels of every shared system
with at most `m` signal values, and `D_α(P_x ‖ Q_x(J_k)) ≤ C_α |M|` for every `x` and every
`0 < α ≤ ∞`. -/
theorem sharedPredictor_spec (hK : (2 * m - 1) * K ≤ k) (hrem : Upper.IsRemoval G a K c Srem)
    (hp0 : 0 < p) (hp : p < 1 / 2) {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : IsSharedSystem G R p (supportBudget m) P π) {α : ℝ≥0∞} (hα : α ≠ 0) (x : Config V) :
    IsLaw (sharedPredictor G R p m k c Srem (localData k P π) x) ∧
      renyiDiv α (P x) (sharedPredictor G R p m k c Srem (localData k P π) x) ≤
        ENNReal.ofReal (capAlpha α p * #(Upper.missing G R c Srem)) := by
  have e : sharedPredictor G R p m k c Srem (localData k P π) x =
      keptPred P (Upper.keptInterior G R c Srem) x :=
    funext fun y => sharedPredictor_localData hK hrem hp0 hp h x y
  rw [e]
  exact keptPred_renyiDiv_le (h.pos hp0 (by linarith)) h.row.2 (shared_noiseBound h hp.le) hp0
    hp.le _ hα x

/-- **Proposition 13, finite form.** Under the budget `|supp S| ≤ m` with `m ≥ 1` and
`k ≥ 2m - 1`, put `K = ⌊k/(2m-1)⌋`. For every order `0 < α ≤ ∞` and `a ≥ 0`,
`P_{α,R,k}(G) ≤ C_α (s_{a,K}(G) + 2 (D+1)^R a)`. -/
theorem predSh_le_support [Nonempty V] {D : ℕ} (hD : MaxDegreeLE G D) (hm : 1 ≤ m)
    (hk : 2 * m - 1 ≤ k) (ha : 0 ≤ a) {α : ℝ≥0∞} (hα : α ≠ 0) (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    predSh G p (supportBudget m) R k α ≤
      capAlpha α p * (sAK G a (k / (2 * m - 1)) + 2 * ((D : ℝ) + 1) ^ R * a) := by
  set K := k / (2 * m - 1) with hKdef
  have hK1 : 1 ≤ K := Nat.div_pos hk (by omega)
  have hK : (2 * m - 1) * K ≤ k := Nat.mul_div_le k (2 * m - 1)
  obtain ⟨c, Srem, hrem⟩ := Upper.exists_removal (G := G) a hK1
  set X := Upper.sFrac G a K + 2 * ((D : ℝ) + 1) ^ R * a with hX
  have hXnn : 0 ≤ X := add_nonneg (Upper.sFrac_nonneg a K) (by positivity)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hcα := capAlpha_nonneg hp0.le (by linarith : p ≤ 1) hα
  have hM := Upper.card_missing_le (R := R) hD ha hrem
  have hdiv : ∀ P π, IsSharedSystem G R p (supportBudget m) P π → ∀ x,
      IsLaw (sharedPredictor G R p m k c Srem (localData k P π) x) ∧
      renyiDiv α (P x) (sharedPredictor G R p m k c Srem (localData k P π) x) ≤
        ENNReal.ofReal (capAlpha α p * X * Fintype.card V) := by
    intro P π hsys x
    obtain ⟨hlaw, hle⟩ := sharedPredictor_spec hK hrem hp0 hp hsys hα x
    refine ⟨hlaw, hle.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hM hcα
  have h := predRisk_le_of_predictor (k := k) (α := α)
    (C := IsSharedSystem G R p (supportBudget m)) _ hdiv
  have h' : ENNReal.ofReal (capAlpha α p * X * Fintype.card V) / Fintype.card V =
      ENNReal.ofReal (capAlpha α p * X) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hcα hXnn), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  rw [h'] at h
  unfold predSh
  rw [← sFrac_eq_sAK]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hcα hXnn) h

end Predictor

end Irrev.Share.Moment
