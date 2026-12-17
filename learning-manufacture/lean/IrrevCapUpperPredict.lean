import IrrevCapUpperAsym

/-! # Upper bounds from one missing region: entropy, memory and prediction

Section "Upper bounds from one missing region" of `capacity.tex`. Take the removal partition of
Lemma 2; `I = ⋃_j I_{F_j}` (`keptInterior`) and `M = V \ I` (`missing`), `|M| ≤ (s + 2 v_R a) n`.

* `keptEntropy_localData`: `H(Y_I | X)` is a function of the panel data (`keptEntropy`).
* `condEntropy_bounds`: `H(Y_I | X) + |M| H_b(η) ≤ H(Y | X) ≤ H(Y_I | X) + |M|` for every positive
  local kernel with noise floor `η` (in model (1), `η = p`).
* `entropyRate_gap_le`: two systems of model (1) with identical panel data have
  `|h_1 - h_2| ≤ C_1 (s_{a,k}(G) + 2 v_R a)` (`D_{R,k}(G) ≤ ...`).
* `memoryRate_le`: a system whose panels are those of independent fair bits (`localData_coin`;
  implied by coin records) has `m_1 ≤ C_1 (s_{a,k}(G) + 2 v_R a)` (`M_{R,k}(G) ≤ ...`).
* `timeAsymmetry_le_of_symmetric_panels`: eq. (10) with `Δ_k = 0`,
  `σ ≤ Γ s_{a,k}(G) + 2 ℓ v_R a` (`A_{R,k}(G) ≤ ...`).
* `predictor`: `Q_x(y) = P_x(y_I) 2^{-|M|}`, computed from the panels; `predictor_spec`:
  for every `x`, `D_1(P_x ‖ Q_x) ≤ C_1 |M|`, `D_∞(P_x ‖ Q_x) ≤ C_∞ |M|` and
  `D_α(P_x ‖ Q_x) ≤ C_α |M|` for every `α ∈ (0, 1) ∪ (1, ∞)`; `prediction_upper` gives the
  bound `P_{α,R,k}(G) ≤ C_α (s_{a,k}(G) + 2 v_R a)` for every order, with one predictor.
-/

noncomputable section

namespace Irrev.Cap.Upper

open Finset Irrev Irrev.Positive

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ}

/-! ## `H(Y_I | X)` from the panels -/

variable (G R) in
/-- `H(Y_I | X) = ∑_j H(Y_{I_{F_j}} | X_{F_j})`, computed from the panels of the removed parts. -/
def keptEntropy (c : V → V) (Srem : Finset V) (D : LocalData V) : ℝ :=
  -∑ i ∈ smallLabels c Srem,
    expectLocal (D (block c i)) (block c i) (fun x y => Real.logb 2 (pData G R c D i x y))

theorem keptEntropy_localData [DecidableRel G.Adj] {a : ℝ} {k : ℕ} {c : V → V}
    {Srem : Finset V} (hrem : IsRemoval G a k c Srem) (T : LocalDynamics G R)
    {π : Config V → ℝ} (hπ : IsStationary T.kernel π) (hP : ∀ x y, 0 < T.kernel x y) :
    keptEntropy G R c Srem (localData k T.kernel π) =
      -∑ x, ∑ y, jointLaw T.kernel π x y *
        Real.logb 2 (cylMass T.kernel x (keptInterior G R c Srem) y) := by
  unfold keptEntropy
  congr 1
  have hi : ∀ i ∈ smallLabels c Srem,
      expectLocal (localData k T.kernel π (block c i)) (block c i)
        (fun x y => Real.logb 2 (pData G R c (localData k T.kernel π) i x y)) =
      ∑ x, ∑ y, jointLaw T.kernel π x y * Real.logb 2 (outProb T x (interior G R c i) y) := by
    intro i hi
    have hloc : IsLocalPair (block c i)
        (fun x y => Real.logb 2 (pData G R c (localData k T.kernel π) i x y)) :=
      fun x x' y y' hx hy => by beta_reduce; rw [pData_local c _ i hx hy]
    rw [localData_block_of_card c (card_block_small hrem hi), expectLocal_panel _ _ hloc]
    simp only [pData_localData_of_card T c hπ hP (card_block_small hrem hi)]
  rw [sum_congr rfl hi, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, cylMass_kernel, outProb_keptInterior,
    Real.logb_prod _ _ fun i _ => (outProb_interior_pos T hP c i x y).ne']

/-- `∑_y P(y|x) log₂(P(y|x)/P_x(y_I)) ∈ [-|M|, -|M| H_b(η)]`. -/
theorem sum_logb_kernel_div_kept_bounds {P : Config V → Config V → ℝ}
    (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1) {η : ℝ} (hη : NoiseBound η P)
    (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2) (x : Config V) (I : Finset V) :
    -(#Iᶜ : ℝ) ≤ ∑ y, P x y * Real.logb 2 (P x y / cylMass P x I y) ∧
      ∑ y, P x y * Real.logb 2 (P x y / cylMass P x I y) ≤ -(#Iᶜ * binEntBits η) := by
  constructor
  · have h := sum_mul_logb_div_le (P x) (cylMass P x I) (fun y => (hP x y).le) (hsum x)
      (cylMass_pos hP x I)
    rw [sum_cylMass_eq hsum, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have e : ∀ y, P x y * Real.logb 2 (cylMass P x I y / P x y) =
        -(P x y * Real.logb 2 (P x y / cylMass P x I y)) := by
      intro y
      rw [Real.logb_div (cylMass_pos hP x I y).ne' (hP x y).ne',
        Real.logb_div (hP x y).ne' (cylMass_pos hP x I y).ne']
      ring
    simp only [e, sum_neg_distrib] at h
    linarith
  · have h := shannonGap_le hP hsum hη hη0 hη2 x I (disjoint_compl_right : Disjoint I Iᶜ)
    unfold shannonGap at h
    simp only [union_compl, compl_univ, card_empty, pow_zero, one_mul, cylMass_univ] at h
    exact h

/-- `H(Y_I | X) + |M| H_b(η) ≤ H(Y | X) ≤ H(Y_I | X) + |M|`. -/
theorem condEntropy_bounds (T : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary T.kernel π) (hP : ∀ x y, 0 < T.kernel x y) {η : ℝ}
    (hη : NoiseBound η T.kernel) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2) (I : Finset V) :
    -∑ x, ∑ y, jointLaw T.kernel π x y * Real.logb 2 (cylMass T.kernel x I y) +
        #Iᶜ * binEntBits η ≤ condEntropy T.kernel π ∧
      condEntropy T.kernel π ≤
        -∑ x, ∑ y, jointLaw T.kernel π x y * Real.logb 2 (cylMass T.kernel x I y) + #Iᶜ := by
  have hsplit : condEntropy T.kernel π =
      -∑ x, ∑ y, jointLaw T.kernel π x y * Real.logb 2 (cylMass T.kernel x I y) -
        ∑ x, π x * ∑ y, T.kernel x y * Real.logb 2 (T.kernel x y / cylMass T.kernel x I y) := by
    unfold condEntropy
    rw [neg_sub_left, neg_inj, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold jointLaw
    rw [Real.logb_div (hP x y).ne' (cylMass_pos hP x I y).ne']
    ring
  have hb := fun x => sum_logb_kernel_div_kept_bounds hP T.sum_kernel hη hη0 hη2 x I
  have hlo : ∑ x, π x * (-(#Iᶜ : ℝ)) ≤
      ∑ x, π x * ∑ y, T.kernel x y * Real.logb 2 (T.kernel x y / cylMass T.kernel x I y) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x).1 (hπ.isLaw.nonneg x)
  have hhi : ∑ x, π x * ∑ y, T.kernel x y * Real.logb 2 (T.kernel x y / cylMass T.kernel x I y) ≤
      ∑ x, π x * (-(#Iᶜ * binEntBits η)) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x).2 (hπ.isLaw.nonneg x)
  rw [← sum_mul, hπ.isLaw.sum_eq_one, one_mul] at hlo hhi
  rw [hsplit]
  constructor <;> linarith

/-! ## Hidden time asymmetry: eq. (10) with `Δ_k = 0` -/

/-- `Δ_k = 0` when every panel on at most `k` sites is time-symmetric, `J_B = J_B^rev`. -/
theorem obsError_eq_zero {k : ℕ} {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : ∀ B : Finset V, #B ≤ k → ∀ x y,
      panel (jointLaw P π) B x y = panel (jointLaw P π) B y x) :
    obsError k P π = 0 := by
  refine le_antisymm ?_ (obsError_nonneg k P π)
  unfold obsError
  refine sup'_le _ _ fun B hB => ?_
  rw [mem_filter] at hB
  unfold panelTV
  simp [h B hB.2]

/-- **Hidden time asymmetry.** A system of model (1) whose panels on at most `k` sites are all
time-symmetric (`Δ_k = 0`) has `σ ≤ Γ s_{a,k}(G) + 2 ℓ v_R a`:
`A_{R,k}(G) ≤ Γ s_{a,k}(G) + 2 ℓ v_R a`. -/
theorem timeAsymmetry_le_of_symmetric_panels [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D)
    {k : ℕ} (hk : (D + 1) ^ R ≤ k) {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hsys : IsFlipSystem G R p P π)
    (hsym : ∀ B : Finset V, #B ≤ k → ∀ x y,
      panel (jointLaw P π) B x y = panel (jointLaw P π) B y x) :
    timeAsymmetry P π ≤ asymConst p * sFrac G a k + logOdds p * (2 * (D + 1) ^ R * a) := by
  have h := prop3 hD hk ha hp0 hp hsys
  rwa [obsError_eq_zero hsym, zero_add] at h

/-! ## Entropy-rate ambiguity -/

/-- Model (1) as a first-wave local dynamics, with its positivity and noise floor. -/
theorem IsFlipSystem.spec {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {P : Config V → Config V → ℝ}
    {π : Config V → ℝ} (h : IsFlipSystem G R p P π) :
    ∃ T : LocalDynamics G R, T.kernel = P ∧ IsStationary P π ∧ (∀ x y, 0 < P x y) ∧
      NoiseBound p P := by
  obtain ⟨S, h0, h1, rfl, hπ⟩ := h
  exact ⟨_, rfl, hπ, flipDyn_kernel_pos S hp0 (by linarith), noiseBound_flipDyn S h0 h1 hp⟩

/-- `|M| ≤ (s + 2 v_R a) n` multiplied by a nonnegative constant, divided by `n`. -/
theorem div_card_le_of_missing [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ}
    (ha : 0 ≤ a) {k : ℕ} {c : V → V} {Srem : Finset V} (hrem : IsRemoval G a k c Srem)
    {C X : ℝ} (hC : 0 ≤ C) (hX : X ≤ C * #(missing G R c Srem)) :
    X / Fintype.card V ≤ C * (sFrac G a k + 2 * (D + 1) ^ R * a) := by
  have hM := card_missing_le (R := R) hD ha hrem
  have hnn : 0 ≤ C * (sFrac G a k + 2 * (D + 1) ^ R * a) :=
    mul_nonneg hC (add_nonneg (sFrac_nonneg a k) (by positivity))
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact hnn
  · rw [div_le_iff₀ (by exact_mod_cast hn)]
    calc X ≤ C * #(missing G R c Srem) := hX
      _ ≤ C * ((sFrac G a k + 2 * (D + 1) ^ R * a) * Fintype.card V) :=
          mul_le_mul_of_nonneg_left hM hC
      _ = _ := by ring

/-- **Entropy-rate ambiguity.** Two systems of model (1) with identical panel data at budget `k`
have entropy rates within `C_1 (s_{a,k}(G) + 2 v_R a)`:
`D_{R,k}(G) ≤ C_1 (s_{a,k}(G) + 2 v_R a)`. -/
theorem entropyRate_gap_le [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) {k : ℕ}
    (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    {P₁ P₂ : Config V → Config V → ℝ} {π₁ π₂ : Config V → ℝ} (h₁ : IsFlipSystem G R p P₁ π₁)
    (h₂ : IsFlipSystem G R p P₂ π₂) (heq : localData k P₁ π₁ = localData k P₂ π₂) :
    |entropyRate P₁ π₁ - entropyRate P₂ π₂| ≤ capOne p * (sFrac G a k + 2 * (D + 1) ^ R * a) := by
  obtain ⟨c, Srem, hrem⟩ := exists_removal (G := G) a hk
  obtain ⟨T₁, rfl, hπ₁, hP₁, hη₁⟩ := h₁.spec hp0 hp
  obtain ⟨T₂, rfl, hπ₂, hP₂, hη₂⟩ := h₂.spec hp0 hp
  set I := keptInterior G R c Srem
  have e₁ := keptEntropy_localData (R := R) hrem T₁ hπ₁ hP₁
  have e₂ := keptEntropy_localData (R := R) hrem T₂ hπ₂ hP₂
  rw [heq] at e₁
  have b₁ := condEntropy_bounds T₁ hπ₁ hP₁ hη₁ hp0.le hp I
  have b₂ := condEntropy_bounds T₂ hπ₂ hP₂ hη₂ hp0.le hp I
  rw [← e₁] at b₁
  rw [← e₂] at b₂
  unfold entropyRate
  rw [← sub_div, abs_div, Nat.abs_cast]
  refine div_card_le_of_missing hD ha hrem (capOne_nonneg p) ?_
  unfold capOne missing
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Memory under coin records -/

theorem cylMass_coinKernel (x : Config V) (I : Finset V) (y : Config V) :
    cylMass coinKernel x I y = ((2 : ℝ) ^ #I)⁻¹ := by
  unfold cylMass coinKernel
  have h := sum_agree_one I y
  have e : ∀ y', (if Agree I y' y then ((2 : ℝ) ^ Fintype.card V)⁻¹ else 0) =
      ((2 : ℝ) ^ Fintype.card V)⁻¹ * (if Agree I y y' then 1 else 0) := by
    intro y'
    by_cases hy : Agree I y' y
    · simp [hy, hy.symm]
    · have : ¬ Agree I y y' := fun h => hy h.symm
      simp [hy, this]
  rw [sum_congr rfl fun y' _ => e y', ← mul_sum, h]
  have hpow : (2 : ℝ) ^ Fintype.card V = 2 ^ #Iᶜ * 2 ^ #I := by
    rw [← pow_add, card_compl, Nat.sub_add_cancel (card_le_univ I)]
  rw [hpow]
  field_simp

/-- The panels of the coin system are those of independent fair bits:
`J_B(x_B, y_B) = 2^{-2|B|}` for `|B| ≤ k`. A system with coin records has these panels, which is
the only consequence of coin records used in `memoryRate_le`. -/
theorem localData_coin (k : ℕ) (B : Finset V) (x y : Config V) :
    localData k coinKernel uniformLaw B x y = if #B ≤ k then (((2 : ℝ) ^ #B)⁻¹) ^ 2 else 0 := by
  unfold localData
  refine if_congr Iff.rfl ?_ rfl
  unfold panel jointLaw coinKernel uniformLaw
  set c : ℝ := ((2 : ℝ) ^ Fintype.card V)⁻¹
  have agree_comm : ∀ u u' : Config V, Agree B u' u ↔ Agree B u u' :=
    fun u u' => ⟨fun h v hv => (h v hv).symm, fun h v hv => (h v hv).symm⟩
  have hsplit : ∀ x' y' : Config V, (if Agree B x' x ∧ Agree B y' y then c * c else 0) =
      c * c * ((if Agree B x x' then (1 : ℝ) else 0) * (if Agree B y y' then (1 : ℝ) else 0)) := by
    intro x' y'
    by_cases h1 : Agree B x x' <;> by_cases h2 : Agree B y y' <;>
      simp [h1, h2, agree_comm x x', agree_comm y y']
  calc ∑ x', ∑ y', (if Agree B x' x ∧ Agree B y' y then c * c else 0)
      = c * c * ((∑ x', if Agree B x x' then (1 : ℝ) else 0) *
          ∑ y', if Agree B y y' then (1 : ℝ) else 0) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun x' _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y' _ => hsplit x' y'
    _ = ((2 : ℝ) ^ #B)⁻¹ ^ 2 := by
        rw [sum_agree_one, sum_agree_one]
        have hpow : (2 : ℝ) ^ Fintype.card V = 2 ^ #Bᶜ * 2 ^ #B := by
          rw [← pow_add, card_compl, Nat.sub_add_cancel (card_le_univ B)]
        simp only [c, hpow]
        field_simp

/-- The coin system has time-symmetric panels (`Δ_k = 0`): the hypotheses of
`timeAsymmetry_le_of_symmetric_panels` and `memoryRate_le` are satisfiable (`isFlipSystem_coin`). -/
theorem panel_coin_symm {k : ℕ} {B : Finset V} (hB : #B ≤ k) (x y : Config V) :
    panel (jointLaw coinKernel uniformLaw) B x y =
      panel (jointLaw coinKernel uniformLaw) B y x := by
  have h1 := localData_coin k B x y
  have h2 := localData_coin k B y x
  simp only [localData, hB, ite_true] at h1 h2
  rw [h1, h2]

/-- **Memory.** A system of model (1) whose panels at budget `k` are those of independent fair bits
(implied by coin records) has `m_1 ≤ C_1 (s_{a,k}(G) + 2 v_R a)`. -/
theorem memoryRate_le [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) {k : ℕ}
    (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hsys : IsFlipSystem G R p P π)
    (hcoin : localData k P π = localData k coinKernel uniformLaw) :
    memoryRate P π ≤ capOne p * (sFrac G a k + 2 * (D + 1) ^ R * a) := by
  obtain ⟨c, Srem, hrem⟩ := exists_removal (G := G) a hk
  obtain ⟨T, rfl, hπ, hP, hη⟩ := hsys.spec hp0 hp
  set I := keptInterior G R c Srem
  -- the coin system
  have hp1 : p ≤ 1 := by linarith
  set T₀ := flipDyn (coinIdeal G R) p hp0.le hp1
  have hT₀ : T₀.kernel = coinKernel := flipDyn_coinIdeal_kernel hp0.le hp1
  have hπ₀ : IsStationary T₀.kernel uniformLaw := hT₀ ▸ isStationary_coin
  have hP₀ : ∀ x y, 0 < T₀.kernel x y := flipDyn_kernel_pos _ hp0 (by linarith)
  have e₀ := keptEntropy_localData (R := R) hrem T₀ hπ₀ hP₀
  rw [hT₀] at e₀
  have hkept₀ : -∑ x, ∑ y, jointLaw coinKernel uniformLaw x y *
      Real.logb 2 (cylMass coinKernel x I y) = #I := by
    simp only [cylMass_coinKernel, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, ← sum_mul]
    have := sum_jointLaw (isStationary_coin (V := V)) (fun x => by
      unfold coinKernel
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by positivity))
    rw [this]; ring
  have e := keptEntropy_localData (R := R) hrem T hπ hP
  rw [hcoin, e₀, hkept₀] at e
  have b := condEntropy_bounds T hπ hP hη hp0.le hp I
  rw [← e] at b
  have hY := outEntropy_le hπ
  unfold memoryRate
  rw [mutualInfo_eq hπ hP]
  refine div_card_le_of_missing hD ha hrem (capOne_nonneg p) ?_
  have hcard : (#I : ℝ) + #Iᶜ = Fintype.card V := by exact_mod_cast card_add_card_compl I
  unfold capOne missing
  nlinarith

/-! ## Prediction -/

variable (G R) in
/-- The predictor `Q_x(y) = P_x(y_I) 2^{-|M|}`, computed from the panels of the removed parts. -/
def predictor (c : V → V) (Srem : Finset V) (D : LocalData V) (x y : Config V) : ℝ :=
  ((2 : ℝ) ^ #(missing G R c Srem))⁻¹ * keptLik G R c Srem D x y

/-- The predictor on the panel data of a system: positive, normalized, and within
`C_1 |M|`, `C_∞ |M|` and `C_α |M|` of every row in the Rényi divergences of orders `1`, `∞` and
`α ∈ (0,1) ∪ (1,∞)`. -/
theorem predictor_spec [DecidableRel G.Adj] {a : ℝ} {k : ℕ} {c : V → V} {Srem : Finset V}
    (hrem : IsRemoval G a k c Srem) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hsys : IsFlipSystem G R p P π) :
    (∀ x y, 0 < predictor G R c Srem (localData k P π) x y) ∧
      (∀ x, ∑ y, predictor G R c Srem (localData k P π) x y = 1) ∧
      (∀ x, klDiv (P x) (predictor G R c Srem (localData k P π) x) ≤
        capOne p * #(missing G R c Srem)) ∧
      (∀ x, maxDiv (P x) (predictor G R c Srem (localData k P π) x) ≤
        capInf p * #(missing G R c Srem)) ∧
      (∀ α : ℝ, 0 < α → α ≠ 1 → ∀ x,
        renyiDiv α (P x) (predictor G R c Srem (localData k P π) x) ≤
          capRenyi α p * #(missing G R c Srem)) := by
  obtain ⟨T, rfl, hπ, hP, hη⟩ := hsys.spec hp0 hp
  set I := keptInterior G R c Srem
  set m := #(missing G R c Srem)
  have hm : m = #Iᶜ := rfl
  have hQ : ∀ x y, predictor G R c Srem (localData k T.kernel π) x y =
      ((2 : ℝ) ^ m)⁻¹ * cylMass T.kernel x I y := by
    intro x y
    unfold predictor
    rw [keptLik_localData T c hrem hπ hP]
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hcyl := cylMass_pos hP
  have hlogQ : ∀ x y,
      Real.logb 2 (T.kernel x y / predictor G R c Srem (localData k T.kernel π) x y) =
        Real.logb 2 (T.kernel x y / cylMass T.kernel x I y) + m := by
    intro x y
    rw [hQ, Real.logb_div (hP x y).ne' (mul_pos (inv_pos.2 h2) (hcyl x I y)).ne',
      Real.logb_mul (inv_pos.2 h2).ne' (hcyl x I y).ne', Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_div (hP x y).ne' (hcyl x I y).ne']
    ring
  refine ⟨fun x y => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun α hα0 hα1 x => ?_⟩
  · rw [hQ]; exact mul_pos (inv_pos.2 h2) (hcyl x I y)
  · simp only [hQ]
    rw [← mul_sum, sum_cylMass_eq T.sum_kernel, ← hm, inv_mul_cancel₀ h2.ne']
  · -- order one
    unfold klDiv
    simp only [hlogQ, mul_add, sum_add_distrib, ← sum_mul, T.sum_kernel, one_mul]
    have := (sum_logb_kernel_div_kept_bounds hP T.sum_kernel hη hp0.le hp x I).2
    rw [← hm] at this
    unfold capOne
    linarith
  · -- order infinity
    rw [maxDiv_le_iff]
    intro y
    rw [hlogQ]
    have hle := cylMass_union_le hη (by linarith) x I (T := Iᶜ) disjoint_compl_right y
    rw [union_compl, cylMass_univ, ← hm] at hle
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (hP x y) hle
    rw [Real.logb_mul (pow_pos (by linarith) _).ne' (hcyl x I y).ne', Real.logb_pow] at hl
    rw [Real.logb_div (hP x y).ne' (hcyl x I y).ne']
    unfold capInf
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
    linarith
  · -- orders `α ∉ {1, ∞}`
    unfold renyiDiv capRenyi renyiEntBit
    have hpow : ∀ y, T.kernel x y ^ α *
        predictor G R c Srem (localData k T.kernel π) x y ^ (1 - α) =
        (2 : ℝ) ^ ((m : ℝ) * (α - 1)) *
          (cylMass T.kernel x univ y ^ α * cylMass T.kernel x I y ^ (1 - α)) := by
      intro y
      rw [hQ, Real.mul_rpow (inv_pos.2 h2).le (hcyl x I y).le, cylMass_univ,
        ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [sum_congr rfl fun y _ => hpow y, ← mul_sum]
    have hG := renyiGap (P := T.kernel) x α I univ
    set Gs := ∑ y, cylMass T.kernel x univ y ^ α * cylMass T.kernel x I y ^ (1 - α)
    have hGpos : 0 < Gs := sum_pos (fun y _ => mul_pos (Real.rpow_pos_of_pos (hcyl x univ y) _)
      (Real.rpow_pos_of_pos (hcyl x I y) _)) univ_nonempty
    have hKpos : 0 < p ^ α + (1 - p) ^ α :=
      add_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos (by linarith) _)
    rw [Real.logb_mul (by positivity) hGpos.ne', Real.logb_rpow (by norm_num) (by norm_num)]
    have hU : I ∪ Iᶜ = univ := union_compl I
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · -- `α < 1`
      have hb := le_renyiGap hP T.sum_kernel hη hp0.le hp hα0.le hlt.le x I
        (disjoint_compl_right : Disjoint I Iᶜ)
      rw [hU, compl_univ, card_empty, pow_zero, one_mul, ← hm] at hb
      unfold renyiGap at hb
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
      have hb := renyiGap_le hP T.sum_kernel hη hp0.le hp hgt.le x I
        (disjoint_compl_right : Disjoint I Iᶜ)
      rw [hU, compl_univ, card_empty, pow_zero, one_mul, ← hm] at hb
      unfold renyiGap at hb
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

/-- **Prediction.** One predictor, computed from the panel data at budget `k`, has for every system
of model (1), every input `x` and every order `α`,
`D_α(P_x ‖ Q_x) / n ≤ C_α (s_{a,k}(G) + 2 v_R a)`;
hence `P_{α,R,k}(G) ≤ C_α (s_{a,k}(G) + 2 v_R a)` for `α = 1`, `α = ∞` and all other `α > 0`. -/
theorem prediction_upper [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) {k : ℕ}
    (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ pred : LocalData V → Config V → Config V → ℝ,
      ∀ P π, IsFlipSystem G R p P π →
        (∀ x y, 0 < pred (localData k P π) x y) ∧
        (∀ x, ∑ y, pred (localData k P π) x y = 1) ∧
        (∀ x, klDiv (P x) (pred (localData k P π) x) / Fintype.card V ≤
          capOne p * (sFrac G a k + 2 * (D + 1) ^ R * a)) ∧
        (∀ x, maxDiv (P x) (pred (localData k P π) x) / Fintype.card V ≤
          capInf p * (sFrac G a k + 2 * (D + 1) ^ R * a)) ∧
        (∀ α : ℝ, 0 < α → α ≠ 1 → ∀ x,
          renyiDiv α (P x) (pred (localData k P π) x) / Fintype.card V ≤
            capRenyi α p * (sFrac G a k + 2 * (D + 1) ^ R * a)) := by
  obtain ⟨c, Srem, hrem⟩ := exists_removal (G := G) a hk
  refine ⟨predictor G R c Srem, fun P π hsys => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := predictor_spec (R := R) hrem hp0 hp hsys
  exact ⟨h1, h2, fun x => div_card_le_of_missing hD ha hrem (capOne_nonneg p) (h3 x),
    fun x => div_card_le_of_missing hD ha hrem (capInf_nonneg hp) (h4 x),
    fun α hα0 hα1 x => div_card_le_of_missing hD ha hrem (capRenyi_nonneg hα0 hα1 hp0 hp)
      (h5 α hα0 hα1 x)⟩

end Irrev.Cap.Upper
