import IrrevShareMixDom

/-! # Lemma 3 in the shared model: the finite form of the sufficiency in Theorem 1

`shared.tex`, sections "Marginals and their missing dependence" and "Entropy and prediction
bounds":

> Given `x, s` the retained interiors use disjoint sets of local seeds and are independent. Given
> `x` alone, each marginal `P_{x,I_j}` equals the law of `Y_{I_j}` given `X_{F_j} = x_{F_j}`. [...]
> The panel determines this conditional law by full support. [...] `T_x = KL(P_{x,I} ‖ Q_{x,I})`.
>
> **Lemma 3.** If `T_x ≤ T` uniformly, then both hidden memory and entropy-rate ambiguity per
> site are bounded by `(|M| C_1 + T)/n`. Indeed `H(Y_I | X) = ∑_j H(Y_{I_j} | X_{F_j}) - E T_X`.
> The sum is known, and `H(Y_M | X, Y_I)` lies between `|M| h(p)` and `|M|`. This gives the
> ambiguity bound. With coin records the sum is `|I|` and `H(Y) ≤ n`, proving the memory bound.

Here the removal partition of Lemma 2 of the base paper is given (`Upper.IsRemoval`, labels
`smallLabels`, interiors `interior`, kept interiors `I = keptInterior`, missing set
`M = missing`), and the transition is a mixture `P = ∑_s w_s P_s` of kernels of local dynamics
`T s`. Given `x`, the readings of the interiors (`readKept`) have the law of a mixture over the
signal of products over the blocks (`pushLaw_readKept_mix`, from `outProb_keptInterior` for each
component), so `IrrevShareMixTotal` gives `T_x ≤ (r-1)_+ H(w)` with `r = |smallLabels|`.

## Main results
* `keptEnt_ge`: `H(Y_I | X = x) ≥ ∑_j H(Y_{I_j} | X = x) - (r-1)_+ H(w)` (eq. (total) at fixed
  input), and `keptEnt_le` (the total correlation is nonnegative).
* `pData_localData_mix`, `keptEntropy_localData_mix`: the panels of `F_j` determine `P_{x,I_j}`,
  hence the sum `∑_j H(Y_{I_j} | X)`.
* `cylMass_interior_coin`: under coin panels, every interior is uniform given every input.
* `mutualInfo_le_mix`: **Lemma 3, memory**: with coin panels,
  `I(X; Y) ≤ |M| (1 - h(η)) + (r-1)_+ H(w)` for a positive mixture with noise floor `η`.
* `condEntropy_gap_le_mix`: **Lemma 3, ambiguity**: two such mixtures with identical panels have
  `|H₁(Y | X) - H₂(Y | X)| ≤ |M| (1 - h(η)) + (r-1)_+ max (H(w₁), H(w₂))`.
* `memoryRate_le_shared`, `entropyRate_gap_le_shared`: the same for shared systems
  (`IsSharedSystem`, `0 < p ≤ 1/2`) under any budget forcing `H(S) ≤ b`:
  `m_1 ≤ (C_1 |M| + (r-1)_+ b)/n` with coin records, and `|h_1 - h_2| ≤ (C_1 |M| + (r-1)_+ b)/n`
  with identical panel data. The order-one entropy budget forces `H(S) ≤ b`
  (`shannon_le_of_renyiBudget_one`), the bit budget forces `H(S) ≤ ⌊b⌋`
  (`shannon_le_of_bitBudget`).
-/

noncomputable section

namespace Irrev.Share.Mix

open Finset Real Irrev Irrev.Cap Irrev.Positive Irrev.Cap.Upper

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Readings of the interiors -/

section Readings

/-- The reading of the sites of `A`: `y` on `A`, `false` elsewhere. -/
def restr (A : Finset V) (y : Config V) : Config V := fun v => if v ∈ A then y v else false

omit [Fintype V] in
theorem restr_eq_iff {A : Finset V} {y y' : Config V} :
    restr A y' = restr A y ↔ Agree A y' y := by
  constructor
  · intro h v hv
    have := congrFun h v
    simpa [restr, hv] using this
  · intro h
    funext v
    by_cases hv : v ∈ A
    · simp [restr, hv, h v hv]
    · simp [restr, hv]

/-- The mass of a fibre of the reading of `A` is the cylinder mass `Pr[Y_A = y_A | X = x]`. -/
theorem pushLaw_restr (P : Config V → Config V → ℝ) (x : Config V) (A : Finset V)
    (y : Config V) : pushLaw (restr A) (P x) (restr A y) = cylMass P x A y := by
  unfold pushLaw cylMass
  rw [sum_filter]
  exact sum_congr rfl fun y' _ => if_congr restr_eq_iff rfl rfl

/-- Images of mixtures are mixtures of images. -/
theorem pushLaw_mix {σ Y Z : Type*} [Fintype σ] [Fintype Y] [DecidableEq Z] (f : Y → Z)
    (w : σ → ℝ) (ρ : σ → Y → ℝ) (z : Z) :
    pushLaw f (fun y => ∑ s, w s * ρ s y) z = ∑ s, w s * pushLaw f (ρ s) z := by
  unfold pushLaw
  rw [sum_comm]
  simp only [mul_sum]

variable (G : SimpleGraph V) (R : ℕ) (c : V → V) (Srem : Finset V)

/-- The labels of the removed blocks, as a type. -/
abbrev Lab := {i // i ∈ smallLabels c Srem}

/-- The readings of the interiors of the removed blocks. -/
def readKept (y : Config V) : Lab c Srem → Config V := fun i => restr (interior G R c i) y

theorem readKept_eq_iff {y y' : Config V} :
    readKept G R c Srem y' = readKept G R c Srem y ↔
      Agree (keptInterior G R c Srem) y' y := by
  rw [keptInterior, agree_biUnion_iff, funext_iff, Subtype.forall]
  exact forall₂_congr fun i _ => restr_eq_iff

theorem pushLaw_readKept (P : Config V → Config V → ℝ) (x y : Config V) :
    pushLaw (readKept G R c Srem) (P x) (readKept G R c Srem y) =
      cylMass P x (keptInterior G R c Srem) y := by
  unfold pushLaw cylMass
  rw [sum_filter]
  exact sum_congr rfl fun y' _ => if_congr (readKept_eq_iff G R c Srem) rfl rfl

/-- Readings of the interiors can be glued: the interiors are disjoint. -/
theorem exists_readKept {z : Lab c Srem → Config V}
    (hz : ∀ i : Lab c Srem, ∃ y, restr (interior G R c i) y = z i) :
    ∃ y, readKept G R c Srem y = z := by
  refine ⟨fun v => if h : c v ∈ smallLabels c Srem then z ⟨c v, h⟩ v else false, ?_⟩
  funext i v
  obtain ⟨yi, hyi⟩ := hz i
  simp only [readKept, restr]
  by_cases hv : v ∈ interior G R c i
  · have hcv : c v = i := (mem_interior.1 hv).1
    have hL : c v ∈ smallLabels c Srem := hcv ▸ i.2
    have hi : (⟨c v, hL⟩ : Lab c Srem) = i := Subtype.ext hcv
    simp only [hv, hL, hi, ite_true, dite_true]
  · simp only [hv, ite_false, ← hyi, restr]

/-- For one local dynamics the readings of the interiors are independent:
`Pr[Y_I = z | X = x] = ∏_j Pr[Y_{I_j} = z_j | X = x]` (`outProb_keptInterior`). -/
theorem pushLaw_readKept_kernel (T : LocalDynamics G R) (x : Config V)
    (z : Lab c Srem → Config V) :
    pushLaw (readKept G R c Srem) (T.kernel x) z =
      ∏ i : Lab c Srem, pushLaw (restr (interior G R c i)) (T.kernel x) (z i) := by
  by_cases hz : ∀ i : Lab c Srem, ∃ y, restr (interior G R c i) y = z i
  · obtain ⟨y, rfl⟩ := exists_readKept G R c Srem hz
    rw [pushLaw_readKept, cylMass_kernel, outProb_keptInterior,
      ← prod_coe_sort (smallLabels c Srem)]
    refine prod_congr rfl fun i _ => ?_
    rw [readKept, pushLaw_restr, cylMass_kernel]
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have h0 : pushLaw (restr (interior G R c i)) (T.kernel x) (z i) = 0 := by
      unfold pushLaw
      exact sum_eq_zero fun y hy => absurd (mem_filter.1 hy).2 (hi y)
    rw [prod_eq_zero (mem_univ i) h0]
    unfold pushLaw
    refine sum_eq_zero fun y hy => ?_
    exact absurd (congrFun (mem_filter.1 hy).2 i) (hi y)

/-- The component laws of the interior readings at input `x`. -/
def compLaw {N : ℕ} (T : Fin N → LocalDynamics G R) (x : Config V) (s : Fin N)
    (i : Lab c Srem) : Config V → ℝ :=
  pushLaw (restr (interior G R c i)) ((T s).kernel x)

theorem compLaw_isLaw {N : ℕ} (T : Fin N → LocalDynamics G R) (x : Config V) (s : Fin N)
    (i : Lab c Srem) : IsLaw (compLaw G R c Srem T x s i) :=
  pushLaw_isLaw ⟨(T s).kernel_nonneg x, (T s).sum_kernel x⟩ _

variable {G R c Srem} {N : ℕ} {w : Fin N → ℝ} {T : Fin N → LocalDynamics G R}
  {P : Config V → Config V → ℝ}

/-- Given `x`, the readings of the interiors under a mixture of local dynamics form a mixture,
over the signal, of products over the blocks. -/
theorem pushLaw_readKept_mix (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) :
    pushLaw (readKept G R c Srem) (P x) = mixLaw w (compLaw G R c Srem T x) := by
  funext z
  have e : P x = fun y => ∑ s, w s * (T s).kernel x y := funext (hPdef x)
  rw [e, pushLaw_mix]
  simp only [mixLaw, prodLaw, compLaw, pushLaw_readKept_kernel]

/-- The marginal of block `j` is the law of `Y_{I_j}` given `X = x`. -/
theorem pushLaw_restr_mix (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) (i : Lab c Srem) :
    pushLaw (restr (interior G R c i)) (P x) = margLaw w (compLaw G R c Srem T x) i := by
  funext z
  have e : P x = fun y => ∑ s, w s * (T s).kernel x y := funext (hPdef x)
  rw [e, pushLaw_mix]
  rfl

/-- `H(Y_I | X = x)` is the entropy of the law of the readings. -/
theorem keptEnt_eq (x : Config V) :
    -∑ y, P x y * logb 2 (cylMass P x (keptInterior G R c Srem) y) =
      shannon (pushLaw (readKept G R c Srem) (P x)) := by
  rw [shannon, sum_pushLaw_mul (readKept G R c Srem) (P x)
    (fun z => logb 2 (pushLaw (readKept G R c Srem) (P x) z))]
  simp only [pushLaw_readKept]

/-- `H(Y_{I_j} | X = x)` is the entropy of the law of the reading of `I_j`. -/
theorem blockEnt_eq (x : Config V) (A : Finset V) :
    -∑ y, P x y * logb 2 (cylMass P x A y) = shannon (pushLaw (restr A) (P x)) := by
  rw [shannon, sum_pushLaw_mul (restr A) (P x) (fun z => logb 2 (pushLaw (restr A) (P x) z))]
  simp only [pushLaw_restr]

/-- **Eq. (total) at a fixed input**:
`H(Y_I | X = x) ≥ ∑_j H(Y_{I_j} | X = x) - (r-1)_+ H(w)`. -/
theorem keptEnt_ge (hw : IsLaw w) (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) :
    ∑ i ∈ smallLabels c Srem, -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) -
        ((#(smallLabels c Srem) - 1 : ℕ) : ℝ) * shannon w ≤
      -∑ y, P x y * logb 2 (cylMass P x (keptInterior G R c Srem) y) := by
  have hμ := compLaw_isLaw G R c Srem T x
  have h := klDiv_mixLaw_le_total hw hμ
  rw [klDiv_mixLaw_eq hw hμ] at h
  rw [keptEnt_eq, pushLaw_readKept_mix hPdef, ← sum_coe_sort (smallLabels c Srem)]
  simp only [blockEnt_eq, pushLaw_restr_mix hPdef]
  rw [← Fintype.card_coe (smallLabels c Srem)]
  linarith

/-- The total correlation is nonnegative: `H(Y_I | X = x) ≤ ∑_j H(Y_{I_j} | X = x)`. -/
theorem keptEnt_le (hw : IsLaw w) (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) :
    -∑ y, P x y * logb 2 (cylMass P x (keptInterior G R c Srem) y) ≤
      ∑ i ∈ smallLabels c Srem, -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) := by
  have hμ := compLaw_isLaw G R c Srem T x
  have h := kl_nonneg (mixLaw_isLaw hw hμ) (margProd_isLaw hw hμ) fun y hy =>
    prod_pos fun j _ => margLaw_pos hw hμ hy j
  rw [← klDiv, klDiv_mixLaw_eq hw hμ] at h
  rw [keptEnt_eq, pushLaw_readKept_mix hPdef, ← sum_coe_sort (smallLabels c Srem)]
  simp only [blockEnt_eq, pushLaw_restr_mix hPdef]
  linarith

end Readings

/-! ## The panels determine the interior laws of a mixture -/

section Panels

variable {G : SimpleGraph V} {R : ℕ} {c : V → V} {Srem : Finset V} {N : ℕ} {w : Fin N → ℝ}
  {T : Fin N → LocalDynamics G R} {P : Config V → Config V → ℝ} {ρ : Config V → ℝ}

/-- Cylinder masses of a mixture are mixtures. -/
theorem cylMass_mix {K : Fin N → Config V → Config V → ℝ}
    (hPdef : ∀ x y, P x y = ∑ s, w s * K s x y) (x : Config V) (C : Finset V) (y : Config V) :
    cylMass P x C y = ∑ s, w s * cylMass (K s) x C y := by
  unfold cylMass
  simp only [hPdef, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y' _ => ?_
  split_ifs <;> simp

theorem sum_mix_eq_one (hw : IsLaw w) (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (x : Config V) : ∑ y, P x y = 1 := by
  simp only [hPdef]
  rw [sum_comm]
  simp only [← mul_sum, (T _).sum_kernel, mul_one, hw.sum_eq_one]

/-- The interior law read from the panel of a set `B ⊇ I` is the conditional law of `Y_I` given
the whole input, whenever the latter depends on the input only inside `B`. -/
theorem condOfPanel_panel_of_congr (hρ : IsStationary P ρ) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) {B I : Finset V} (hI : I ⊆ B)
    (hcongr : ∀ x x' y, Agree B x' x → cylMass P x' I y = cylMass P x I y) (x y : Config V) :
    condOfPanel (panel (jointLaw P ρ) B) B I x y = cylMass P x I y := by
  unfold condOfPanel panelProb
  rw [expectLocal_panel _ _ (patternInd_local subset_rfl hI x y),
    expectLocal_panel _ _ (patternInd_local subset_rfl (empty_subset _) x y),
    sum_pattern_jointLaw, sum_pattern_jointLaw]
  have num : (∑ x', if Agree B x' x then ρ x' * cylMass P x' I y else 0) =
      cylMass P x I y * ∑ x', if Agree B x' x then ρ x' else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun x' _ => ?_
    split_ifs with h
    · rw [hcongr x x' y h]; ring
    · simp
  have den : (∑ x', if Agree B x' x then ρ x' * cylMass P x' ∅ y else 0) =
      ∑ x', if Agree B x' x then ρ x' else 0 := by
    refine sum_congr rfl fun x' _ => ?_
    rw [cylMass_empty, hsum, mul_one]
  have hpos : 0 < ∑ x', if Agree B x' x then ρ x' else 0 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x' =>
      if Agree B x' x then ρ x' else 0) (fun x' _ => ?_) (mem_univ x))
    · simp only [Agree.refl, ite_true]
      exact stationary_pos hρ hP x
    · split_ifs
      · exact hρ.isLaw.nonneg x'
      · exact le_rfl
  rw [num, den, mul_div_assoc, div_self hpos.ne', mul_one]

/-- Given `x`, the law of the outputs on the interior of a block depends on `x` only inside the
block, also for a mixture of local dynamics. -/
theorem cylMass_interior_congr_mix (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (i : V) {x x' : Config V} (h : Agree (block c i) x' x) (y : Config V) :
    cylMass P x' (interior G R c i) y = cylMass P x (interior G R c i) y := by
  rw [cylMass_mix hPdef, cylMass_mix hPdef]
  refine sum_congr rfl fun s _ => ?_
  rw [cylMass_kernel, cylMass_kernel, outProb_interior_congr (T s) c i h y]

/-- The panels determine the marginal of every interior: `P_{x,I_j}` is the law of `Y_{I_j}`
given `X_{F_j} = x_{F_j}`, read from the panel of `F_j`. -/
theorem pData_localData_mix [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (hrem : IsRemoval G a k c Srem) (hw : IsLaw w)
    (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (hρ : IsStationary P ρ)
    (hpos : ∀ x y, 0 < P x y) {i : V} (hi : i ∈ smallLabels c Srem) (x y : Config V) :
    pData G R c (localData k P ρ) i x y = cylMass P x (interior G R c i) y := by
  unfold pData
  rw [localData_block_of_card c (card_block_small hrem hi)]
  exact condOfPanel_panel_of_congr hρ hpos (sum_mix_eq_one hw hPdef) (interior_subset_block i)
    (fun x x' y h => cylMass_interior_congr_mix hPdef i h y) x y

omit [DecidableEq V] in
theorem coinKernel_pos (x y : Config V) : 0 < coinKernel x y := by
  unfold coinKernel; positivity

theorem sum_coinKernel (x : Config V) : ∑ y, coinKernel x y = 1 := by
  unfold coinKernel
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- Under coin panels every retained interior is uniform given every input. -/
theorem cylMass_interior_coin [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (hrem : IsRemoval G a k c Srem) (hw : IsLaw w)
    (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (hρ : IsStationary P ρ)
    (hpos : ∀ x y, 0 < P x y) (hcoin : localData k P ρ = localData k coinKernel uniformLaw)
    {i : V} (hi : i ∈ smallLabels c Srem) (x y : Config V) :
    cylMass P x (interior G R c i) y = ((2 : ℝ) ^ #(interior G R c i))⁻¹ := by
  rw [← pData_localData_mix hrem hw hPdef hρ hpos hi, hcoin]
  unfold pData
  rw [localData_block_of_card c (card_block_small hrem hi),
    condOfPanel_panel_of_congr isStationary_coin coinKernel_pos sum_coinKernel
      (interior_subset_block i) (fun x x' y _ => by rw [cylMass_coinKernel, cylMass_coinKernel])
      x y]
  exact cylMass_coinKernel x _ y

/-- `-∑_x ∑_y J(x,y) f(x,y) = ∑_x ρ(x) (-∑_y P(y|x) f(x,y))`. -/
theorem neg_sum_jointLaw (f : Config V → Config V → ℝ) :
    -∑ x, ∑ y, jointLaw P ρ x y * f x y = ∑ x, ρ x * -∑ y, P x y * f x y := by
  simp only [jointLaw, mul_assoc, ← mul_sum, mul_neg, sum_neg_distrib]

/-- The panel estimate of `∑_j H(Y_{I_j} | X)` is exact for a mixture of local dynamics. -/
theorem keptEntropy_localData_mix [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (hrem : IsRemoval G a k c Srem) (hw : IsLaw w)
    (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (hρ : IsStationary P ρ)
    (hpos : ∀ x y, 0 < P x y) :
    keptEntropy G R c Srem (localData k P ρ) =
      ∑ x, ρ x * ∑ i ∈ smallLabels c Srem,
        -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) := by
  unfold keptEntropy
  have hi : ∀ i ∈ smallLabels c Srem,
      expectLocal (localData k P ρ (block c i)) (block c i)
        (fun x y => logb 2 (pData G R c (localData k P ρ) i x y)) =
      ∑ x, ∑ y, jointLaw P ρ x y * logb 2 (cylMass P x (interior G R c i) y) := by
    intro i hi
    have hloc : IsLocalPair (block c i)
        (fun x y => logb 2 (pData G R c (localData k P ρ) i x y)) :=
      fun x x' y y' hx hy => by beta_reduce; rw [pData_local c _ i hx hy]
    rw [localData_block_of_card c (card_block_small hrem hi), expectLocal_panel _ _ hloc]
    simp only [pData_localData_mix hrem hw hPdef hρ hpos hi]
  rw [sum_congr rfl hi, ← sum_neg_distrib]
  simp only [neg_sum_jointLaw]
  rw [sum_comm]
  simp only [mul_sum]

/-- `H(Y_I | X) + |M| h(η) ≤ H(Y | X) ≤ H(Y_I | X) + |M|` for every positive kernel with noise
floor `η` (as `Upper.condEntropy_bounds`, without a local dynamics). -/
theorem condEntropy_bounds_gen (hρ : IsStationary P ρ) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) {η : ℝ} (hη : NoiseBound η P) (hη0 : 0 ≤ η)
    (hη2 : η ≤ 1 / 2) (I : Finset V) :
    -∑ x, ∑ y, jointLaw P ρ x y * logb 2 (cylMass P x I y) + #Iᶜ * binEntBits η ≤
        condEntropy P ρ ∧
      condEntropy P ρ ≤ -∑ x, ∑ y, jointLaw P ρ x y * logb 2 (cylMass P x I y) + #Iᶜ := by
  have hsplit : condEntropy P ρ =
      -∑ x, ∑ y, jointLaw P ρ x y * logb 2 (cylMass P x I y) -
        ∑ x, ρ x * ∑ y, P x y * logb 2 (P x y / cylMass P x I y) := by
    unfold condEntropy
    rw [neg_sub_left, neg_inj, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold jointLaw
    rw [logb_div (hP x y).ne' (cylMass_pos hP x I y).ne']
    ring
  have hb := fun x => sum_logb_kernel_div_kept_bounds hP hsum hη hη0 hη2 x I
  have hlo : ∑ x, ρ x * (-(#Iᶜ : ℝ)) ≤
      ∑ x, ρ x * ∑ y, P x y * logb 2 (P x y / cylMass P x I y) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x).1 (hρ.isLaw.nonneg x)
  have hhi : ∑ x, ρ x * ∑ y, P x y * logb 2 (P x y / cylMass P x I y) ≤
      ∑ x, ρ x * (-(#Iᶜ * binEntBits η)) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x).2 (hρ.isLaw.nonneg x)
  rw [← sum_mul, hρ.isLaw.sum_eq_one, one_mul] at hlo hhi
  rw [hsplit]
  constructor <;> linarith

end Panels

/-! ## Lemma 3 for mixtures of local dynamics -/

section Lemma3

variable {G : SimpleGraph V} {R : ℕ} {c : V → V} {Srem : Finset V}

theorem card_keptInterior :
    #(keptInterior G R c Srem) = ∑ i ∈ smallLabels c Srem, #(interior G R c i) := by
  unfold keptInterior
  refine card_biUnion fun i _ j _ hij => ?_
  rw [Function.onFun, disjoint_left]
  intro v hvi hvj
  exact hij ((mem_interior.1 hvi).1.symm.trans (mem_interior.1 hvj).1)

theorem sum_mul_sub_const {ρ : Config V → ℝ} (hρ : IsLaw ρ) (A : Config V → ℝ) (C : ℝ) :
    ∑ x, ρ x * (A x - C) = ∑ x, ρ x * A x - C := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hρ.sum_eq_one, one_mul]

variable {N : ℕ} {w : Fin N → ℝ} {T : Fin N → LocalDynamics G R}
  {P : Config V → Config V → ℝ} {ρ : Config V → ℝ}

/-- Eq. (total) averaged over the input: `H(Y_I | X) ≥ ∑_j H(Y_{I_j} | X) - (r-1)_+ H(w)`. -/
theorem keptEnt_avg_ge (hw : IsLaw w) (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (hρ : IsLaw ρ) :
    ∑ x, ρ x * ∑ i ∈ smallLabels c Srem,
        -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) -
        ((#(smallLabels c Srem) - 1 : ℕ) : ℝ) * shannon w ≤
      -∑ x, ∑ y, jointLaw P ρ x y * logb 2 (cylMass P x (keptInterior G R c Srem) y) := by
  rw [neg_sum_jointLaw (fun x y => logb 2 (cylMass P x (keptInterior G R c Srem) y)),
    ← sum_mul_sub_const hρ]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (keptEnt_ge hw hPdef x) (hρ.nonneg x)

/-- Subadditivity averaged over the input: `H(Y_I | X) ≤ ∑_j H(Y_{I_j} | X)`. -/
theorem keptEnt_avg_le (hw : IsLaw w) (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (hρ : IsLaw ρ) :
    -∑ x, ∑ y, jointLaw P ρ x y * logb 2 (cylMass P x (keptInterior G R c Srem) y) ≤
      ∑ x, ρ x * ∑ i ∈ smallLabels c Srem,
        -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) := by
  rw [neg_sum_jointLaw (fun x y => logb 2 (cylMass P x (keptInterior G R c Srem) y))]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (keptEnt_le hw hPdef x) (hρ.nonneg x)

/-- **Lemma 3, memory, for a mixture of local dynamics.** If `P = ∑_s w_s P^{(s)}` mixes local
dynamics, has noise floor `η ≤ 1/2`, and its panels at budget `k` are those of independent fair
bits, then `I(X; Y) ≤ |M| (1 - h(η)) + (r - 1)_+ H(w)`, where `r` is the number of removed
blocks and `M` the set of sites outside their interiors. -/
theorem mutualInfo_le_mix [DecidableRel G.Adj] {a : ℝ} {k : ℕ} (hrem : IsRemoval G a k c Srem)
    (hw : IsLaw w) (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y)
    (hρ : IsStationary P ρ) (hpos : ∀ x y, 0 < P x y) {η : ℝ} (hη : NoiseBound η P)
    (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    (hcoin : localData k P ρ = localData k coinKernel uniformLaw) :
    mutualInfo P ρ ≤ #(missing G R c Srem) * (1 - binEntBits η) +
      ((#(smallLabels c Srem) - 1 : ℕ) : ℝ) * shannon w := by
  set I := keptInterior G R c Srem
  have hsum := sum_mix_eq_one hw hPdef
  have e : ∀ x, ∑ i ∈ smallLabels c Srem,
      -∑ y, P x y * logb 2 (cylMass P x (interior G R c i) y) = #I := by
    intro x
    rw [card_keptInterior]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    simp only [cylMass_interior_coin hrem hw hPdef hρ hpos hcoin hi, logb_inv, logb_pow,
      logb_self_eq_one one_lt_two, mul_one, mul_neg, sum_neg_distrib, neg_neg, ← sum_mul,
      hsum, one_mul]
  have hA := keptEnt_avg_ge (c := c) (Srem := Srem) hw hPdef hρ.isLaw
  simp only [e, ← sum_mul, hρ.isLaw.sum_eq_one, one_mul] at hA
  have hb := (condEntropy_bounds_gen hρ hpos hsum hη hη0 hη2 I).1
  have hY := outEntropy_le hρ
  have hcard : (#I : ℝ) + #Iᶜ = Fintype.card V := by exact_mod_cast card_add_card_compl I
  have hM : missing G R c Srem = Iᶜ := rfl
  rw [mutualInfo_eq hρ hpos, hM]
  linarith

/-- **Lemma 3, entropy rate, for mixtures of local dynamics.** Two mixtures of local dynamics
with noise floor `η ≤ 1/2` and the same panels at budget `k` have
`|H₁(Y | X) - H₂(Y | X)| ≤ |M| (1 - h(η)) + (r - 1)_+ max(H(w₁), H(w₂))`. -/
theorem condEntropy_gap_le_mix [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (hrem : IsRemoval G a k c Srem) {N₁ N₂ : ℕ} {w₁ : Fin N₁ → ℝ} {w₂ : Fin N₂ → ℝ}
    {T₁ : Fin N₁ → LocalDynamics G R} {T₂ : Fin N₂ → LocalDynamics G R}
    {P₁ P₂ : Config V → Config V → ℝ} {ρ₁ ρ₂ : Config V → ℝ} (hw₁ : IsLaw w₁) (hw₂ : IsLaw w₂)
    (hP₁ : ∀ x y, P₁ x y = ∑ s, w₁ s * (T₁ s).kernel x y)
    (hP₂ : ∀ x y, P₂ x y = ∑ s, w₂ s * (T₂ s).kernel x y)
    (hρ₁ : IsStationary P₁ ρ₁) (hρ₂ : IsStationary P₂ ρ₂) (hpos₁ : ∀ x y, 0 < P₁ x y)
    (hpos₂ : ∀ x y, 0 < P₂ x y) {η : ℝ} (hη₁ : NoiseBound η P₁) (hη₂ : NoiseBound η P₂)
    (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2) (heq : localData k P₁ ρ₁ = localData k P₂ ρ₂) :
    |condEntropy P₁ ρ₁ - condEntropy P₂ ρ₂| ≤ #(missing G R c Srem) * (1 - binEntBits η) +
      ((#(smallLabels c Srem) - 1 : ℕ) : ℝ) * max (shannon w₁) (shannon w₂) := by
  set I := keptInterior G R c Srem
  have e₁ := keptEntropy_localData_mix hrem hw₁ hP₁ hρ₁ hpos₁
  have e₂ := keptEntropy_localData_mix hrem hw₂ hP₂ hρ₂ hpos₂
  rw [heq, e₂] at e₁
  have a₁ := keptEnt_avg_ge (c := c) (Srem := Srem) hw₁ hP₁ hρ₁.isLaw
  have a₂ := keptEnt_avg_ge (c := c) (Srem := Srem) hw₂ hP₂ hρ₂.isLaw
  have u₁ := keptEnt_avg_le (c := c) (Srem := Srem) hw₁ hP₁ hρ₁.isLaw
  have u₂ := keptEnt_avg_le (c := c) (Srem := Srem) hw₂ hP₂ hρ₂.isLaw
  have b₁ := condEntropy_bounds_gen hρ₁ hpos₁ (sum_mix_eq_one hw₁ hP₁) hη₁ hη0 hη2 I
  have b₂ := condEntropy_bounds_gen hρ₂ hpos₂ (sum_mix_eq_one hw₂ hP₂) hη₂ hη0 hη2 I
  have hr : (0 : ℝ) ≤ ((#(smallLabels c Srem) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have m₁ := mul_le_mul_of_nonneg_left (le_max_left (shannon w₁) (shannon w₂)) hr
  have m₂ := mul_le_mul_of_nonneg_left (le_max_right (shannon w₁) (shannon w₂)) hr
  have hM : missing G R c Srem = Iᶜ := rfl
  rw [hM, abs_le]
  constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]

end Lemma3

/-! ## Lemma 3 for the shared model -/

section Shared

variable {G : SimpleGraph V} {R : ℕ} {c : V → V} {Srem : Finset V}
  {P : Config V → Config V → ℝ} {ρ : Config V → ℝ}

/-- A system of the shared model with `0 ≤ p ≤ 1/2` mixes local dynamics and has noise floor `p`.
-/
theorem exists_mix_of_shared {p : ℝ} {B : SignalBudget} (h : IsSharedSystem G R p B P ρ)
    (hp : p ≤ 1 / 2) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (T : Fin N → LocalDynamics G R), IsLaw w ∧ B N w ∧
      (∀ x y, P x y = ∑ s, w s * (T s).kernel x y) ∧ NoiseBound p P ∧ IsStationary P ρ := by
  obtain ⟨N, w, Pc, hw, hB, hc, hP, hρ⟩ := h
  choose S h0 h1 hS using hc
  have hPdef : ∀ x y, P x y = ∑ s, w s * (flipDyn (S s) p (h0 s) (h1 s)).kernel x y := by
    intro x y
    simp only [hP, hS]
  refine ⟨N, w, fun s => flipDyn (S s) p (h0 s) (h1 s), hw, hB, hPdef, fun x y v => ?_, hρ⟩
  rw [hPdef, hPdef, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (noiseBound_flipDyn (S s) (h0 s) (h1 s) hp x y v) (hw.nonneg s)

/-- **Lemma 3 for the shared model, memory.** Let the budget `B` force `H(w) ≤ b` (in bits). A
system of the shared model with `0 < p ≤ 1/2` and coin records at budget `k` has
`m_1 ≤ (C_1 |M| + (r - 1)_+ b) / n` for every removal partition, `r` removed blocks and missing
set `M`. -/
theorem memoryRate_le_shared [DecidableRel G.Adj] {a : ℝ} {k : ℕ} (hrem : IsRemoval G a k c Srem)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {B : SignalBudget} {b : ℝ}
    (hBH : ∀ (N : ℕ) (w : Fin N → ℝ), IsLaw w → B N w → shannon w ≤ b)
    (h : IsSharedSystem G R p B P ρ) (hcoin : CoinRecords k P ρ) :
    memoryRate P ρ ≤ (capOne p * #(missing G R c Srem) +
      ((#(smallLabels c Srem) - 1 : ℕ) : ℝ) * b) / Fintype.card V := by
  have hpos := h.pos hp0 (by linarith)
  obtain ⟨N, w, T, hw, hB, hPdef, hη, hρ⟩ := exists_mix_of_shared h hp
  have hI := mutualInfo_le_mix hrem hw hPdef hρ hpos hη hp0.le hp hcoin.localData_eq
  have hr : (0 : ℝ) ≤ ((#(smallLabels c Srem) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb := mul_le_mul_of_nonneg_left (hBH N w hw hB) hr
  unfold memoryRate
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold capOne
  linarith

/-- **Lemma 3 for the shared model, entropy rate.** Let the budget `B` force `H(w) ≤ b`. Two
systems of the shared model with `0 < p ≤ 1/2` and the same panels at budget `k` have
`|h₁ - h₂| ≤ (C_1 |M| + (r - 1)_+ b) / n` for every removal partition. -/
theorem entropyRate_gap_le_shared [DecidableRel G.Adj] {a : ℝ} {k : ℕ}
    (hrem : IsRemoval G a k c Srem) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {B : SignalBudget}
    {b : ℝ} (hBH : ∀ (N : ℕ) (w : Fin N → ℝ), IsLaw w → B N w → shannon w ≤ b)
    {P₁ P₂ : Config V → Config V → ℝ} {ρ₁ ρ₂ : Config V → ℝ}
    (h₁ : IsSharedSystem G R p B P₁ ρ₁) (h₂ : IsSharedSystem G R p B P₂ ρ₂)
    (heq : localData k P₁ ρ₁ = localData k P₂ ρ₂) :
    |entropyRate P₁ ρ₁ - entropyRate P₂ ρ₂| ≤ (capOne p * #(missing G R c Srem) +
      ((#(smallLabels c Srem) - 1 : ℕ) : ℝ) * b) / Fintype.card V := by
  have hpos₁ := h₁.pos hp0 (by linarith)
  have hpos₂ := h₂.pos hp0 (by linarith)
  obtain ⟨N₁, w₁, T₁, hw₁, hB₁, hP₁, hη₁, hρ₁⟩ := exists_mix_of_shared h₁ hp
  obtain ⟨N₂, w₂, T₂, hw₂, hB₂, hP₂, hη₂, hρ₂⟩ := exists_mix_of_shared h₂ hp
  have hg := condEntropy_gap_le_mix hrem hw₁ hw₂ hP₁ hP₂ hρ₁ hρ₂ hpos₁ hpos₂ hη₁ hη₂ hp0.le hp heq
  have hr : (0 : ℝ) ≤ ((#(smallLabels c Srem) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb := mul_le_mul_of_nonneg_left (max_le (hBH N₁ w₁ hw₁ hB₁) (hBH N₂ w₂ hw₂ hB₂)) hr
  unfold entropyRate
  rw [← sub_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold capOne
  linarith

/-- The Shannon entropy budget `H(w) ≤ b` is the entropy budget of order one. -/
theorem shannon_le_of_renyiBudget_one {b : ℝ} {N : ℕ} {w : Fin N → ℝ}
    (hB : renyiBudget 1 b N w) : shannon w ≤ b := by
  rw [← renyiEnt_one]; exact hB

/-- Under the bit budget, `H(w) ≤ ⌊b⌋`. -/
theorem shannon_le_of_bitBudget {b : ℝ} {N : ℕ} {w : Fin N → ℝ} (hB : bitBudget b N w)
    (hw : IsLaw w) : shannon w ≤ ⌊b⌋₊ := by
  have hterm : ∀ s, -(w s * logb 2 (w s)) ≤ w s * ⌊b⌋₊ := by
    intro s
    rcases (hw.nonneg s).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hle : logb 2 ((2 : ℝ) ^ (-(⌊b⌋₊ : ℝ))) ≤ logb 2 (w s) :=
        logb_le_logb_of_le one_lt_two (by positivity) (bitBudget_atom hB s hpos)
      rw [logb_rpow two_pos (by norm_num)] at hle
      nlinarith
  calc shannon w = ∑ s, -(w s * logb 2 (w s)) := by rw [shannon, sum_neg_distrib]
    _ ≤ ∑ s, w s * ⌊b⌋₊ := sum_le_sum fun s _ => hterm s
    _ = ⌊b⌋₊ := by rw [← sum_mul, hw.sum_eq_one, one_mul]

end Shared

end Irrev.Share.Mix
