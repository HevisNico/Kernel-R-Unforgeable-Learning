import IrrevPositiveBlocks

/-! # Estimates from two-frame panels, eq. (6)

For a partition into blocks of at most `k` sites, everything in eq. (6) is computed from the
local data at budget `k`.

Main results
* `expectLocal_pairPanel`, `expectLocal_panel`: the expectation of a function that depends only
  on the sites of `B` (in both frames) is a function of the panel `J_B` (`expectLocal`).
* `condOfPanel_localData`: the interior law `p_B(y_{I_B} | x_B)` computed from the panel `J_B`
  alone (`condOfPanel`) equals the conditional law of `Y_{I_B}` given the whole input.
* `blockEntropy_bounds`: `0 ≤ h - n⁻¹ ∑_B H(Y_{I_B} | X_B) ≤ b / n`, and
  `entropyEstimator_localData` identifies the estimator built from local data with this sum.
* `abs_timeAsymmetry_sub_le`: `|σ - n⁻¹ E_J f| ≤ b L / n` with `f(x, y) = log A(x,y) - log A(y,x)`,
  and `asymmetryEstimator_localData` identifies the estimator with `n⁻¹ E_J f`.
* `kernelPredictor_*`: the predictor `Q = 2^{-b} A` is a positive normalized kernel with
  `|log (P / Q)| ≤ b L` everywhere.
* `sum_mul_logb_div_le` (Gibbs' inequality in bits) and `timeAsymmetry_eq` (the second form of
  eq. (3), using stationarity).
-/

noncomputable section

namespace Irrev.Positive

open Finset Irrev

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Gibbs' inequality and eq. (3) -/

/-- Gibbs' inequality in bits: `∑ p log₂ (q / p) ≤ log₂ ∑ q` for a law `p` and positive `q`. -/
theorem sum_mul_logb_div_le {α : Type*} [Fintype α] (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (hq : ∀ a, 0 < q a) :
    ∑ a, p a * Real.logb 2 (q a / p a) ≤ Real.logb 2 (∑ a, q a) := by
  have hα : (univ : Finset α).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hp1
    norm_num at hp1
  have hS : 0 < ∑ a, q a := sum_pos (fun a _ => hq a) hα
  set S := ∑ a, q a with hSdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ a, p a * Real.logb 2 (q a / p a) ≤
      (q a / S - p a) / Real.log 2 + p a * Real.logb 2 S := by
    intro a
    rcases (hp a).eq_or_lt with h | h
    · rw [← h]
      simp only [zero_mul, sub_zero, add_zero]
      exact div_nonneg (div_nonneg (hq a).le hS.le) hlog2.le
    · have hqa := hq a
      have e : Real.logb 2 (q a / p a) = Real.logb 2 (q a / (p a * S)) + Real.logb 2 S := by
        rw [Real.logb_div hqa.ne' h.ne', Real.logb_div hqa.ne' (mul_pos h hS).ne',
          Real.logb_mul h.ne' hS.ne']
        ring
      rw [e, mul_add]
      have hx : 0 < q a / (p a * S) := div_pos hqa (mul_pos h hS)
      have hl := Real.log_le_sub_one_of_pos hx
      have : p a * Real.logb 2 (q a / (p a * S)) ≤ (q a / S - p a) / Real.log 2 := by
        unfold Real.logb
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlog2]
        calc p a * Real.log (q a / (p a * S)) ≤ p a * (q a / (p a * S) - 1) :=
              mul_le_mul_of_nonneg_left hl h.le
          _ = q a / S - p a := by field_simp
      linarith
  calc ∑ a, p a * Real.logb 2 (q a / p a)
      ≤ ∑ a, ((q a / S - p a) / Real.log 2 + p a * Real.logb 2 S) := sum_le_sum fun a _ => key a
    _ = Real.logb 2 S := by
        rw [sum_add_distrib, ← sum_div, sum_sub_distrib, ← sum_div, ← sum_mul, hp1, ← hSdef,
          div_self hS.ne']
        ring

/-- The stationary law of a positive kernel is positive. -/
theorem stationary_pos {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) (y : Config V) : 0 < π y := by
  obtain ⟨x₀, -, hx₀⟩ : ∃ x ∈ (univ : Finset (Config V)), 0 < π x := by
    by_contra h
    simp only [mem_univ, true_and, not_exists, not_lt] at h
    have : ∑ x, π x ≤ 0 := sum_nonpos fun x _ => h x
    rw [hπ.isLaw.sum_eq_one] at this
    norm_num at this
  rw [← hπ.invariant y]
  exact lt_of_lt_of_le (mul_pos hx₀ (hP x₀ y))
    (single_le_sum (fun x _ => mul_nonneg (hπ.isLaw.nonneg x) (hP x y).le) (mem_univ x₀))

/-- The second form of eq. (3): by stationarity, `n σ = E_J log₂ (P(Y|X) / P(X|Y))`. -/
theorem timeAsymmetry_eq {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1) :
    timeAsymmetry P π = (∑ x, ∑ y, jointLaw P π x y *
      (Real.logb 2 (P x y) - Real.logb 2 (P y x))) / Fintype.card V := by
  unfold timeAsymmetry
  congr 1
  have hπp := stationary_pos hπ hP
  have split : ∀ x y, jointLaw P π x y * Real.logb 2 (jointLaw P π x y / jointLaw P π y x) =
      jointLaw P π x y * (Real.logb 2 (P x y) - Real.logb 2 (P y x)) +
        (π x * P x y * Real.logb 2 (π x) - π x * P x y * Real.logb 2 (π y)) := by
    intro x y
    unfold jointLaw
    rw [Real.logb_div (mul_pos (hπp x) (hP x y)).ne' (mul_pos (hπp y) (hP y x)).ne',
      Real.logb_mul (hπp x).ne' (hP x y).ne', Real.logb_mul (hπp y).ne' (hP y x).ne']
    ring
  simp only [split, sum_add_distrib, sum_sub_distrib]
  have e1 : ∑ x, ∑ y, π x * P x y * Real.logb 2 (π x) = ∑ x, π x * Real.logb 2 (π x) := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, ← mul_sum, hsum x, mul_one]
  have e2 : ∑ x, ∑ y, π x * P x y * Real.logb 2 (π y) = ∑ y, π y * Real.logb 2 (π y) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, hπ.invariant y]
  rw [e1, e2, sub_self, add_zero]

omit [Fintype V] in
/-- A positive kernel satisfying (2) on a nonempty set of sites has `η ≤ 1/2`. -/
theorem eta_le_half {η : ℝ} {P : Config V → Config V → ℝ} (hη : NoiseBound η P)
    (hP : ∀ x y, 0 < P x y) (v : V) : η ≤ 1 / 2 := by
  let x : Config V := fun _ => false
  let y : Config V := fun _ => false
  have h1 := hη x y v
  have h2 := hη x (flipAt y v) v
  rw [Positive.flipAt_flipAt] at h2
  have hs : 0 < P x y + P x (flipAt y v) := add_pos (hP _ _) (hP _ _)
  have : 2 * η * (P x y + P x (flipAt y v)) ≤ 1 * (P x y + P x (flipAt y v)) := by
    nlinarith
  have := le_of_mul_le_mul_right this hs
  linarith

/-- The noise bound gives `P(y | x) ≥ η^n`. -/
theorem pow_card_le_kernel {η : ℝ} {P : Config V → Config V → ℝ} (hη : NoiseBound η P)
    (hη0 : 0 ≤ η) (hsum : ∀ x, ∑ y, P x y = 1) (x y : Config V) :
    η ^ Fintype.card V ≤ P x y := by
  have h := cylMass_union_ge hη hη0 x ∅ (T := univ) (disjoint_empty_left _) y
  rw [cylMass_empty, hsum x, mul_one, empty_union, cylMass_univ, card_univ] at h
  exact h

/-- The stationary law of a kernel satisfying (2) has `π(x) ≥ η^n`. -/
theorem pow_card_le_stationary {η : ℝ} {P : Config V → Config V → ℝ} (hη : NoiseBound η P)
    (hη0 : 0 ≤ η) (hsum : ∀ x, ∑ y, P x y = 1) {π : Config V → ℝ} (hπ : IsStationary P π)
    (y : Config V) : η ^ Fintype.card V ≤ π y := by
  rw [← hπ.invariant y]
  calc η ^ Fintype.card V = ∑ x, π x * η ^ Fintype.card V := by
        rw [← sum_mul, hπ.isLaw.sum_eq_one, one_mul]
    _ ≤ ∑ x, π x * P x y := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (pow_card_le_kernel hη hη0 hsum x y) (hπ.isLaw.nonneg x)

/-! ## Expectations of block-local functions from panels -/

/-- The configuration equal to `x` on `B` and `false` elsewhere (a canonical representative of
the pattern `x_B`). -/
def proj (B : Finset V) (x : Config V) : Config V := fun v => if v ∈ B then x v else false

omit [Fintype V] in
theorem proj_proj (B : Finset V) (x : Config V) : proj B (proj B x) = proj B x := by
  funext v; unfold proj; split_ifs <;> rfl

omit [Fintype V] in
theorem agree_proj (B : Finset V) (x : Config V) : Agree B x (proj B x) := fun v hv => by
  simp [proj, hv]

omit [Fintype V] in
theorem proj_eq_iff {B : Finset V} {x z : Config V} :
    proj B z = x ↔ proj B x = x ∧ Agree B z x := by
  constructor
  · rintro rfl
    exact ⟨proj_proj B z, agree_proj B z⟩
  · rintro ⟨h1, h2⟩
    funext v
    by_cases hv : v ∈ B
    · simp [proj, hv, h2 v hv]
    · rw [← h1]; simp [proj, hv]

/-- `g` depends on its two configurations only through their values on `B`. -/
def IsLocalPair (B : Finset V) (g : Config V → Config V → ℝ) : Prop :=
  ∀ x x' y y', Agree B x x' → Agree B y y' → g x y = g x' y'

/-- The expectation of a `B`-local function computed from a panel of `B` (a law of
`(X_B, Y_B)` written on full configurations). -/
def expectLocal (DB : Config V → Config V → ℝ) (B : Finset V)
    (g : Config V → Config V → ℝ) : ℝ :=
  ∑ x, ∑ y, if proj B x = x ∧ proj B y = y then DB x y * g x y else 0

/-- The law of `(X_B, Y_B)` for two configuration-valued maps `X, Y` under weights `N`. -/
def pairPanel {Ω : Type*} [Fintype Ω] (N : Ω → ℝ) (X Y : Ω → Config V) (B : Finset V)
    (x y : Config V) : ℝ :=
  ∑ ω, if Agree B (X ω) x ∧ Agree B (Y ω) y then N ω else 0

theorem expectLocal_pairPanel {Ω : Type*} [Fintype Ω] (N : Ω → ℝ) (X Y : Ω → Config V)
    (B : Finset V) {g : Config V → Config V → ℝ} (hg : IsLocalPair B g) :
    expectLocal (pairPanel N X Y B) B g = ∑ ω, N ω * g (X ω) (Y ω) := by
  unfold expectLocal pairPanel
  have step : ∀ x y, (if proj B x = x ∧ proj B y = y then
      (∑ ω, if Agree B (X ω) x ∧ Agree B (Y ω) y then N ω else 0) * g x y else 0) =
        ∑ ω, if proj B (X ω) = x then (if proj B (Y ω) = y then N ω * g x y else 0) else 0 := by
    intro x y
    by_cases h : proj B x = x ∧ proj B y = y
    · rw [ite_eq_left h, sum_mul]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h1 : Agree B (X ω) x
      · by_cases h2 : Agree B (Y ω) y
        · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (proj_eq_iff.2 ⟨h.1, h1⟩),
            ite_eq_left (proj_eq_iff.2 ⟨h.2, h2⟩)]
        · rw [ite_eq_right fun h' => h2 h'.2, zero_mul, ite_eq_left (proj_eq_iff.2 ⟨h.1, h1⟩),
            ite_eq_right fun h' => h2 (proj_eq_iff.1 h').2]
      · rw [ite_eq_right fun h' => h1 h'.1, zero_mul,
          ite_eq_right fun h' => h1 (proj_eq_iff.1 h').2]
    · rw [ite_eq_right h]
      symm
      refine sum_eq_zero fun ω _ => ?_
      by_cases h1 : proj B (X ω) = x
      · rw [ite_eq_left h1]
        refine ite_eq_right fun h2 => absurd ⟨?_, ?_⟩ h
        · rw [← h1, proj_proj]
        · rw [← h2, proj_proj]
      · exact ite_eq_right h1
  simp only [step]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_eq_single (proj B (X ω)) fun x hx => sum_eq_zero fun y _ => ite_eq_right
    fun h => hx h.symm]
  rw [Fintype.sum_eq_single (proj B (Y ω)) fun y hy => by
    rw [ite_eq_left rfl, ite_eq_right fun h => hy h.symm]]
  rw [ite_eq_left rfl, ite_eq_left rfl,
    hg _ _ _ _ (agree_proj B (X ω)).symm (agree_proj B (Y ω)).symm]

theorem panel_eq_pairPanel (J : Config V → Config V → ℝ) (B : Finset V) :
    panel J B = pairPanel (fun p : Config V × Config V => J p.1 p.2) Prod.fst Prod.snd B := by
  funext x y
  unfold panel pairPanel
  rw [Fintype.sum_prod_type]

/-- Expectations of `B`-local functions are functions of the panel `J_B`. -/
theorem expectLocal_panel (J : Config V → Config V → ℝ) (B : Finset V)
    {g : Config V → Config V → ℝ} (hg : IsLocalPair B g) :
    expectLocal (panel J B) B g = ∑ x, ∑ y, J x y * g x y := by
  rw [panel_eq_pairPanel, expectLocal_pairPanel _ _ _ B hg, Fintype.sum_prod_type]

/-! ## The interior law computed from a panel -/

/-- The indicator of the pattern `(x_A, y_C)`. -/
def patternInd (A C : Finset V) (x y : Config V) (x' y' : Config V) : ℝ :=
  if Agree A x' x ∧ Agree C y' y then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem patternInd_local {A C B : Finset V} (hA : A ⊆ B) (hC : C ⊆ B) (x y : Config V) :
    IsLocalPair B (patternInd A C x y) := by
  intro x₁ x₂ y₁ y₂ hx hy
  have e1 : Agree A x₁ x ↔ Agree A x₂ x :=
    ⟨fun h => (hx.mono hA).symm.trans h, fun h => (hx.mono hA).trans h⟩
  have e2 : Agree C y₁ y ↔ Agree C y₂ y :=
    ⟨fun h => (hy.mono hC).symm.trans h, fun h => (hy.mono hC).trans h⟩
  unfold patternInd
  simp only [e1, e2]

/-- `Pr[X_A = x_A, Y_C = y_C]` read from a panel `DB` of a set `B ⊇ A ∪ C`. -/
def panelProb (DB : Config V → Config V → ℝ) (B A C : Finset V) (x y : Config V) : ℝ :=
  expectLocal DB B (patternInd A C x y)

/-- The interior law `p_B(y_I | x_B) = Pr[X_B = x_B, Y_I = y_I] / Pr[X_B = x_B]`, computed from
the panel `DB = J_B` alone. -/
def condOfPanel (DB : Config V → Config V → ℝ) (B I : Finset V) (x y : Config V) : ℝ :=
  panelProb DB B B I x y / panelProb DB B B ∅ x y

theorem condOfPanel_congr (DB : Config V → Config V → ℝ) {B I : Finset V} (hI : I ⊆ B)
    {x x' y y' : Config V} (hx : Agree B x x') (hy : Agree B y y') :
    condOfPanel DB B I x y = condOfPanel DB B I x' y' := by
  have e : ∀ A C : Finset V, A ⊆ B → C ⊆ B →
      patternInd A C x y = patternInd A C x' y' := by
    intro A C hA hC
    funext x₁ y₁
    have e1 : Agree A x₁ x ↔ Agree A x₁ x' :=
      ⟨fun h => h.trans (hx.mono hA), fun h => h.trans (hx.mono hA).symm⟩
    have e2 : Agree C y₁ y ↔ Agree C y₁ y' :=
      ⟨fun h => h.trans (hy.mono hC), fun h => h.trans (hy.mono hC).symm⟩
    unfold patternInd
    simp only [e1, e2]
  unfold condOfPanel panelProb
  rw [e B I subset_rfl hI, e B ∅ subset_rfl (empty_subset _)]

theorem sum_pattern_jointLaw (P : Config V → Config V → ℝ) (π : Config V → ℝ)
    (A C : Finset V) (x y : Config V) :
    ∑ x', ∑ y', jointLaw P π x' y' * patternInd A C x y x' y' =
      ∑ x', if Agree A x' x then π x' * cylMass P x' C y else 0 := by
  refine sum_congr rfl fun x' _ => ?_
  unfold patternInd cylMass jointLaw
  split_ifs with h
  · rw [mul_sum]
    refine sum_congr rfl fun y' _ => ?_
    by_cases h' : Agree C y' y <;> simp [h, h']
  · refine sum_eq_zero fun y' _ => ?_
    simp [h]

/-- The panel of `B` from the input law and the conditional law of `Y_B` given the whole input:
`J_B(x_B, y_B) = ∑_{x' : x'_B = x_B} π(x') Pr[Y_B = y_B | X = x']`. -/
theorem panel_jointLaw_eq (P : Config V → Config V → ℝ) (π : Config V → ℝ) (B : Finset V)
    (x y : Config V) :
    panel (jointLaw P π) B x y = ∑ x', if Agree B x' x then π x' * cylMass P x' B y else 0 := by
  rw [← sum_pattern_jointLaw P π B B x y]
  unfold panel patternInd
  refine sum_congr rfl fun x' _ => sum_congr rfl fun y' _ => ?_
  split_ifs <;> simp

/-- A tool for the converse of Theorem 1: systems with the same stationary law and the same
conditional law of `Y_B` given the whole input, for every `|B| ≤ k`, have the same local data at
budget `k`. -/
theorem localData_eq_of_cylMass_eq {k : ℕ} {P₁ P₂ : Config V → Config V → ℝ}
    {π : Config V → ℝ}
    (h : ∀ B : Finset V, B.card ≤ k → ∀ x y, cylMass P₁ x B y = cylMass P₂ x B y) :
    localData k P₁ π = localData k P₂ π := by
  rw [localData_eq_iff]
  intro B hB
  funext x y
  rw [panel_jointLaw_eq, panel_jointLaw_eq]
  refine sum_congr rfl fun x' _ => ?_
  rw [h B hB x' y]

variable {G : SimpleGraph V} {R : ℕ}

/-- The interior law read from the panel of a block (eq. (5)'s `p_B`) is the conditional law of
the interior outputs given the *whole* input. -/
theorem condOfPanel_panel (S : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary S.kernel π) (hP : ∀ x y, 0 < S.kernel x y) (c : V → V) (i : V)
    (x y : Config V) :
    condOfPanel (panel (jointLaw S.kernel π) (block c i)) (block c i) (interior G R c i) x y =
      outProb S x (interior G R c i) y := by
  have hI := interior_subset_block (G := G) (R := R) (c := c) i
  unfold condOfPanel panelProb
  rw [expectLocal_panel _ _ (patternInd_local subset_rfl hI x y),
    expectLocal_panel _ _ (patternInd_local subset_rfl (empty_subset _) x y),
    sum_pattern_jointLaw, sum_pattern_jointLaw]
  have num : (∑ x', if Agree (block c i) x' x then
      π x' * cylMass S.kernel x' (interior G R c i) y else 0) =
        outProb S x (interior G R c i) y * ∑ x', if Agree (block c i) x' x then π x' else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun x' _ => ?_
    split_ifs with h
    · rw [cylMass_kernel, outProb_interior_congr S c i h y]; ring
    · simp
  have den : (∑ x', if Agree (block c i) x' x then π x' * cylMass S.kernel x' ∅ y else 0) =
      ∑ x', if Agree (block c i) x' x then π x' else 0 := by
    refine sum_congr rfl fun x' _ => ?_
    rw [cylMass_empty, S.sum_kernel, mul_one]
  have hpos : 0 < ∑ x', if Agree (block c i) x' x then π x' else 0 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x' =>
      if Agree (block c i) x' x then π x' else 0) (fun x' _ => ?_) (mem_univ x))
    · simp only [Agree.refl, ite_true]
      exact stationary_pos hπ hP x
    · split_ifs
      · exact hπ.isLaw.nonneg x'
      · exact le_rfl
  rw [num, den, mul_div_assoc, div_self hpos.ne', mul_one]

/-! ## The estimators built from local data -/

variable (G R)

/-- The interior law of block `i` computed from the local data. -/
def pData (c : V → V) (D : LocalData V) (i : V) (x y : Config V) : ℝ :=
  condOfPanel (D (block c i)) (block c i) (interior G R c i) x y

/-- The entropy estimator `n⁻¹ ∑_B H(Y_{I_B} | X_B)`, computed from local data. -/
def entropyEstimator (c : V → V) (D : LocalData V) : ℝ :=
  (∑ i, expectLocal (D (block c i)) (block c i)
    (fun x y => -Real.logb 2 (pData G R c D i x y))) / Fintype.card V

/-- The asymmetry estimator `n⁻¹ E_J f`, `f(x, y) = log A(x, y) - log A(y, x)`, computed from
local data (the reversed terms are also expectations of block-local functions). -/
def asymmetryEstimator (c : V → V) (D : LocalData V) : ℝ :=
  (∑ i, expectLocal (D (block c i)) (block c i)
    (fun x y => Real.logb 2 (pData G R c D i x y) - Real.logb 2 (pData G R c D i y x))) /
      Fintype.card V

/-- The kernel predictor `Q(y | x) = 2^{-b} A(x, y)`, computed from local data. -/
def kernelPredictor (c : V → V) (D : LocalData V) (x y : Config V) : ℝ :=
  ((2 : ℝ) ^ numBoundary G R c)⁻¹ * ∏ i, pData G R c D i x y

variable {G R}

theorem pData_local (c : V → V) (D : LocalData V) (i : V) {x x' y y' : Config V}
    (hx : Agree (block c i) x x') (hy : Agree (block c i) y y') :
    pData G R c D i x y = pData G R c D i x' y' :=
  condOfPanel_congr _ (interior_subset_block i) hx hy

theorem localData_block {P : Config V → Config V → ℝ} {π : Config V → ℝ} {c : V → V} {k : ℕ}
    (hc : IsBlockLabeling c k) (i : V) :
    localData k P π (block c i) = panel (jointLaw P π) (block c i) := by
  have hk : (block c i).card ≤ k := hc i
  funext x y
  simp [localData, hk]

/-- With blocks of at most `k` sites, the interior laws computed from the local data at budget
`k` are the true conditional interior laws. -/
theorem pData_localData (S : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary S.kernel π) (hP : ∀ x y, 0 < S.kernel x y) {c : V → V} {k : ℕ}
    (hc : IsBlockLabeling c k) (i : V) (x y : Config V) :
    pData G R c (localData k S.kernel π) i x y = outProb S x (interior G R c i) y := by
  unfold pData
  rw [localData_block hc]
  exact condOfPanel_panel S hπ hP c i x y

theorem outProb_interior_pos (S : LocalDynamics G R) (hP : ∀ x y, 0 < S.kernel x y)
    (c : V → V) (i : V) (x y : Config V) : 0 < outProb S x (interior G R c i) y := by
  rw [← cylMass_kernel]
  refine lt_of_lt_of_le (hP x y) ?_
  rw [← cylMass_univ (P := S.kernel) x y]
  exact cylMass_anti S.kernel_nonneg (subset_univ _) x y

theorem logb_blockLik (S : LocalDynamics G R) (hP : ∀ x y, 0 < S.kernel x y) (c : V → V)
    (x y : Config V) :
    Real.logb 2 (blockLik S c x y) = ∑ i, Real.logb 2 (outProb S x (interior G R c i) y) :=
  Real.logb_prod _ _ fun i _ => (outProb_interior_pos S hP c i x y).ne'

theorem sum_jointLaw {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hπ : IsStationary P π)
    (hsum : ∀ x, ∑ y, P x y = 1) : ∑ x, ∑ y, jointLaw P π x y = 1 := by
  unfold jointLaw
  simp only [← mul_sum, hsum, mul_one]
  exact hπ.isLaw.sum_eq_one

/-- The entropy estimator applied to the local data equals `-n⁻¹ E_J log₂ A`, i.e.
`n⁻¹ ∑_B H(Y_{I_B} | X_B)`. -/
theorem entropyEstimator_localData (S : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary S.kernel π) (hP : ∀ x y, 0 < S.kernel x y) {c : V → V} {k : ℕ}
    (hc : IsBlockLabeling c k) :
    entropyEstimator G R c (localData k S.kernel π) =
      (-∑ x, ∑ y, jointLaw S.kernel π x y * Real.logb 2 (blockLik S c x y)) /
        Fintype.card V := by
  unfold entropyEstimator
  congr 1
  have hi : ∀ i, expectLocal (localData k S.kernel π (block c i)) (block c i)
      (fun x y => -Real.logb 2 (pData G R c (localData k S.kernel π) i x y)) =
        ∑ x, ∑ y, jointLaw S.kernel π x y *
          -Real.logb 2 (outProb S x (interior G R c i) y) := by
    intro i
    have hloc : IsLocalPair (block c i)
        (fun x y => -Real.logb 2 (pData G R c (localData k S.kernel π) i x y)) :=
      fun x x' y y' hx hy => by beta_reduce; rw [pData_local c _ i hx hy]
    rw [localData_block hc i, expectLocal_panel _ _ hloc]
    simp only [pData_localData S hπ hP hc]
  rw [sum_congr rfl fun i _ => hi i, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [logb_blockLik S hP c x y, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- The asymmetry estimator applied to the local data equals `n⁻¹ E_J f` with
`f(x, y) = log₂ A(x, y) - log₂ A(y, x)`. -/
theorem asymmetryEstimator_localData (S : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary S.kernel π) (hP : ∀ x y, 0 < S.kernel x y) {c : V → V} {k : ℕ}
    (hc : IsBlockLabeling c k) :
    asymmetryEstimator G R c (localData k S.kernel π) =
      (∑ x, ∑ y, jointLaw S.kernel π x y *
        (Real.logb 2 (blockLik S c x y) - Real.logb 2 (blockLik S c y x))) /
          Fintype.card V := by
  unfold asymmetryEstimator
  congr 1
  have hi : ∀ i, expectLocal (localData k S.kernel π (block c i)) (block c i)
      (fun x y => Real.logb 2 (pData G R c (localData k S.kernel π) i x y) -
        Real.logb 2 (pData G R c (localData k S.kernel π) i y x)) =
        ∑ x, ∑ y, jointLaw S.kernel π x y *
          (Real.logb 2 (outProb S x (interior G R c i) y) -
            Real.logb 2 (outProb S y (interior G R c i) x)) := by
    intro i
    have hloc : IsLocalPair (block c i)
        (fun x y => Real.logb 2 (pData G R c (localData k S.kernel π) i x y) -
          Real.logb 2 (pData G R c (localData k S.kernel π) i y x)) :=
      fun x x' y y' hx hy => by
        beta_reduce; rw [pData_local c _ i hx hy, pData_local c _ i hy hx]
    rw [localData_block hc i, expectLocal_panel _ _ hloc]
    simp only [pData_localData S hπ hP hc]
  rw [sum_congr rfl fun i _ => hi i, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [logb_blockLik S hP c x y, logb_blockLik S hP c y x, ← mul_sum, ← sum_sub_distrib]

/-- Eq. (6), first line: `0 ≤ h - n⁻¹ ∑_B H(Y_{I_B} | X_B) ≤ b / n`. Only the conditional
entropy of the `b` boundary bits is lost; no lower bound on transition probabilities enters
(positivity only avoids `log 0`). -/
theorem blockEntropy_bounds (S : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary S.kernel π) (hP : ∀ x y, 0 < S.kernel x y) (c : V → V) :
    0 ≤ entropyRate S.kernel π -
        (-∑ x, ∑ y, jointLaw S.kernel π x y * Real.logb 2 (blockLik S c x y)) /
          Fintype.card V ∧
      entropyRate S.kernel π -
        (-∑ x, ∑ y, jointLaw S.kernel π x y * Real.logb 2 (blockLik S c x y)) /
          Fintype.card V ≤ numBoundary G R c / Fintype.card V := by
  have hdiff : entropyRate S.kernel π -
      (-∑ x, ∑ y, jointLaw S.kernel π x y * Real.logb 2 (blockLik S c x y)) /
        Fintype.card V =
      (∑ x, π x * ∑ y, S.kernel x y *
        Real.logb 2 (blockLik S c x y / S.kernel x y)) / Fintype.card V := by
    unfold entropyRate condEntropy
    rw [← sub_div]
    congr 1
    rw [neg_sub_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold jointLaw
    rw [Real.logb_div (blockLik_pos S c hP x y).ne' (hP x y).ne']
    ring
  rw [hdiff]
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  constructor
  · refine div_nonneg (sum_nonneg fun x _ => mul_nonneg (hπ.isLaw.nonneg x)
      (sum_nonneg fun y _ => mul_nonneg (hP x y).le ?_)) hn
    exact Real.logb_nonneg (by norm_num)
      ((one_le_div (hP x y)).2 (kernel_le_blockLik S c x y))
  · refine div_le_div_of_nonneg_right ?_ hn
    calc ∑ x, π x * ∑ y, S.kernel x y * Real.logb 2 (blockLik S c x y / S.kernel x y)
        ≤ ∑ x, π x * (numBoundary G R c : ℝ) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hπ.isLaw.nonneg x)
          have := sum_mul_logb_div_le (S.kernel x) (blockLik S c x)
            (fun y => (hP x y).le) (S.sum_kernel x) (blockLik_pos S c hP x)
          rw [sum_blockLik, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
          exact this
      _ = numBoundary G R c := by rw [← sum_mul, hπ.isLaw.sum_eq_one, one_mul]

/-- Eq. (6), second line: `|σ - n⁻¹ E_J f| ≤ b L / n` with `L = log₂ (1/η)`. -/
theorem abs_timeAsymmetry_sub_le (S : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary S.kernel π) (hP : ∀ x y, 0 < S.kernel x y) {η : ℝ}
    (hη : NoiseBound η S.kernel) (hη0 : 0 < η) (c : V → V) :
    |timeAsymmetry S.kernel π -
        (∑ x, ∑ y, jointLaw S.kernel π x y *
          (Real.logb 2 (blockLik S c x y) - Real.logb 2 (blockLik S c y x))) /
            Fintype.card V| ≤
      numBoundary G R c * Real.logb 2 (1 / η) / Fintype.card V := by
  rw [timeAsymmetry_eq hπ hP S.sum_kernel, ← sub_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set bL := (numBoundary G R c : ℝ) * Real.logb 2 (1 / η)
  have hpt : ∀ x y, |(Real.logb 2 (S.kernel x y) - Real.logb 2 (S.kernel y x)) -
      (Real.logb 2 (blockLik S c x y) - Real.logb 2 (blockLik S c y x))| ≤ bL := by
    intro x y
    obtain ⟨a1, a2⟩ := logb_kernel_sub_logb_blockLik S c hη hη0 hP x y
    obtain ⟨b1, b2⟩ := logb_kernel_sub_logb_blockLik S c hη hη0 hP y x
    rw [abs_le]
    constructor <;> linarith
  rw [← sum_sub_distrib]
  calc |∑ x, (∑ y, jointLaw S.kernel π x y *
          (Real.logb 2 (S.kernel x y) - Real.logb 2 (S.kernel y x)) -
        ∑ y, jointLaw S.kernel π x y *
          (Real.logb 2 (blockLik S c x y) - Real.logb 2 (blockLik S c y x)))|
      = |∑ x, ∑ y, jointLaw S.kernel π x y *
          ((Real.logb 2 (S.kernel x y) - Real.logb 2 (S.kernel y x)) -
            (Real.logb 2 (blockLik S c x y) - Real.logb 2 (blockLik S c y x)))| := by
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun y _ => ?_
        ring
    _ ≤ ∑ x, ∑ y, jointLaw S.kernel π x y * bL := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        have hJ : 0 ≤ jointLaw S.kernel π x y :=
          mul_nonneg (hπ.isLaw.nonneg x) (S.kernel_nonneg x y)
        rw [abs_mul, abs_of_nonneg hJ]
        exact mul_le_mul_of_nonneg_left (hpt x y) hJ
    _ = bL := by
        simp only [← sum_mul]
        rw [sum_jointLaw hπ S.sum_kernel, one_mul]

omit [Fintype V] [DecidableEq V] in
/-- `η ≤ 1/2` gives `L = log₂ (1/η) ≥ 1`. -/
theorem one_le_logb_inv {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) : 1 ≤ Real.logb 2 (1 / η) :=
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (1 / η) := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by rw [le_div_iff₀ hη0]; linarith)

/-- The kernel predictor applied to the local data is `2^{-b} A`. -/
theorem kernelPredictor_localData (S : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary S.kernel π) (hP : ∀ x y, 0 < S.kernel x y) {c : V → V} {k : ℕ}
    (hc : IsBlockLabeling c k) (x y : Config V) :
    kernelPredictor G R c (localData k S.kernel π) x y =
      ((2 : ℝ) ^ numBoundary G R c)⁻¹ * blockLik S c x y := by
  unfold kernelPredictor blockLik
  simp only [pData_localData S hπ hP hc]

/-- The predictor `Q = 2^{-b} A` is a positive normalized kernel with `|log₂ (P / Q)| ≤ b L`
everywhere (eq. (5) and `η ≤ 1/2`). -/
theorem kernelPredictor_spec (S : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary S.kernel π) (hP : ∀ x y, 0 < S.kernel x y) {η : ℝ}
    (hη : NoiseBound η S.kernel) (hη0 : 0 < η) {c : V → V} {k : ℕ}
    (hc : IsBlockLabeling c k) :
    (∀ x y, 0 < kernelPredictor G R c (localData k S.kernel π) x y) ∧
      (∀ x, ∑ y, kernelPredictor G R c (localData k S.kernel π) x y = 1) ∧
        ∀ x y, |Real.logb 2 (S.kernel x y / kernelPredictor G R c (localData k S.kernel π) x y)|
          ≤ numBoundary G R c * Real.logb 2 (1 / η) := by
  simp only [kernelPredictor_localData S hπ hP hc]
  have h2b : (0 : ℝ) < 2 ^ numBoundary G R c := pow_pos (by norm_num) _
  refine ⟨fun x y => mul_pos (inv_pos.2 h2b) (blockLik_pos S c hP x y), fun x => ?_,
    fun x y => ?_⟩
  · rw [← mul_sum, sum_blockLik, inv_mul_cancel₀ h2b.ne']
  · have hA := blockLik_pos S c hP x y
    obtain ⟨d1, d2⟩ := logb_kernel_sub_logb_blockLik S c hη hη0 hP x y
    rw [Real.logb_div (hP x y).ne' (mul_pos (inv_pos.2 h2b) hA).ne',
      Real.logb_mul (inv_pos.2 h2b).ne' hA.ne', Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    rcases Nat.eq_zero_or_pos (numBoundary G R c) with hb | hb
    · rw [hb] at d1 ⊢
      simp only [Nat.cast_zero, zero_mul, neg_zero] at d1 ⊢
      rw [abs_le]; constructor <;> linarith
    · obtain ⟨v, -⟩ := card_pos.1 hb
      have hη2 := eta_le_half hη hP v
      have hL : 1 ≤ Real.logb 2 (1 / η) := one_le_logb_inv hη0 hη2
      have hbpos : (0 : ℝ) ≤ numBoundary G R c := Nat.cast_nonneg _
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith

end Irrev.Positive
