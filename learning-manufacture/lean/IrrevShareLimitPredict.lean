import IrrevShareLimitMemory
import IrrevShareMomentLimit

/-!
# Prediction under a budget of fair bits

"When does shared randomness change what a graph can hide?", section "Entropy and prediction
bounds":

> **Lemma 4.** Let `Q_{x,I}` be a law of the outputs on `I` and `Q_x = Q_{x,I} ⊗ U_M`. Then
> `D_α(P_x ‖ Q_x) ≤ D_α(P_{x,I} ‖ Q_{x,I}) + |M| C_α` for every `0 < α ≤ ∞`.   (extend)

With the product of the marginals of the retained interiors, `Q_{x,I} = ⊗_j P_{x,I_j}`, the
bound on every draw gives `D_α(P_{x,I} ‖ Q_{x,I}) ≤ (r - 1)_+ ⌊b⌋` under `⌊b⌋` shared fair bits,
and each `P_{x,I_j}` is read from the panel of its block. Hence
`P_{α,R,k}(G) ≤ C_α (s_{a,k}(G) + 2 (D+1)^R a) + (r - 1)_+ ⌊b⌋ / n` and, after merging
(`(r - 1)_+ ≤ 2n/k`), the first row of Theorem 1 for every order: with `b_k = o(k)` fair bits the
prediction risk has the limit `C_α θ(𝒢)` for every `0 < α ≤ ∞`.

Here `Q_{x,I}` is given by a positive function `q` of `y_I` and both laws of (extend) are extended
by the uniform law on `M`, `Q = 2^{-|M|} q` (`extPred`) and `P_{x,I} ⊗ U_M = keptPred P I x`;
extending both arguments by the same uniform factor does not change a Rényi divergence, so the
right side of (extend) is `D_α(P_{x,I} ⊗ U_M ‖ Q_{x,I} ⊗ U_M)`. The proof conditions on `y_I`:
the chain rule of `IrrevCapUpperChain` carries a weight `g(y_I)` (`renyiGapW_le`,
`le_renyiGapW`).

## Main results
* `renyiGapW_le`, `le_renyiGapW`: the conditional power sums of `Y_D` given `X = x, Y_{C'}`,
  weighted by a function of `y_{C'}`.
* `renyiDiv_extPred_le`: **Lemma 4 (extend)** for every order.
* `prodPred`, `prodPred_isLaw`, `keptPred_le_prodPred`: the product-of-marginals predictor
  `(⊗_{j ∈ L} P_{x,I_j}) ⊗ U_M` and the bound on every draw `P_{x,I} ≤ 2^{(r-1)_+ ⌊b⌋} Q_{x,I}`.
* `renyiDiv_prodPred_le`: `D_α(P_x ‖ Q_x) ≤ C_α |M| + (r-1)_+ ⌊b⌋` for every shared system.
* `panelPred_localData`: the predictor is computed from the panels.
* `predSh_le_bits`: `P_{α,R,k}(G) ≤ C_α (s_{a,k}(G) + 2 (D+1)^R a) + 2 ⌊b⌋ / k`.
* `theorem1_prediction_bits`: **Theorem 1, first row, column "Fair bits"**: with `b_k ≥ 0`,
  `b_k = o(k)`, `sup_R limsup_k sup_G P_{α,R,k}(G) = C_α θ(𝒢)` for every `0 < α ≤ ∞`, and the same
  with `liminf`.
-/

noncomputable section

namespace Irrev.Share.Limit

open Finset Filter Topology Real Irrev Irrev.Cap Irrev.Positive Irrev.Share.Mix
open Irrev.Cap.Upper hiding renyiDiv maxDiv
open scoped ENNReal

/-! ## Weighted chain rules -/

section Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Config V → Config V → ℝ}

/-- `∑_y c_C(y)^a c_{C'}(y)^{1-a} g(y)`: the power sums of `Upper.renyiGap` with a weight. -/
def renyiGapW (P : Config V → Config V → ℝ) (x : Config V) (a : ℝ) (C' C : Finset V)
    (g : Config V → ℝ) : ℝ :=
  ∑ y, cylMass P x C y ^ a * cylMass P x C' y ^ (1 - a) * g y

theorem renyiGapW_self (hP : ∀ x y, 0 < P x y) (x : Config V) (a : ℝ) (C : Finset V)
    (g : Config V → ℝ) : renyiGapW P x a C C g = ∑ y, cylMass P x C y * g y := by
  unfold renyiGapW
  refine sum_congr rfl fun y _ => ?_
  rw [← rpow_add (cylMass_pos hP x C y), add_sub_cancel, rpow_one]

/-- The pair `(y, y^v)` in the weighted power sums. -/
theorem renyiGapW_pair (hP : ∀ x y, 0 < P x y) {η : ℝ} (hη : NoiseBound η P) (x : Config V)
    {C' C : Finset V} (hC : C' ⊆ C) {v : V} (hv : v ∉ C) (a : ℝ) {g : Config V → ℝ}
    (hg : ∀ y y', Agree C' y y' → g y = g y') (y : Config V) :
    ∃ t, η ≤ t ∧ t ≤ 1 - η ∧
      cylMass P x (insert v C) y ^ a * cylMass P x C' y ^ (1 - a) * g y +
          cylMass P x (insert v C) (flipAt y v) ^ a * cylMass P x C' (flipAt y v) ^ (1 - a) *
            g (flipAt y v) =
        (t ^ a + (1 - t) ^ a) * (cylMass P x C y ^ a * cylMass P x C' y ^ (1 - a) * g y) := by
  have hvC' : v ∉ C' := fun h => hv (hC h)
  rw [cylMass_flipAt hvC' x y, hg _ _ (agree_flipAt hvC' y)]
  obtain ⟨t, ht1, ht2, he⟩ := pair_rpow hP hη x hv a y
  refine ⟨t, ht1, ht2, ?_⟩
  calc cylMass P x (insert v C) y ^ a * cylMass P x C' y ^ (1 - a) * g y +
        cylMass P x (insert v C) (flipAt y v) ^ a * cylMass P x C' y ^ (1 - a) * g y
      = (cylMass P x (insert v C) y ^ a + cylMass P x (insert v C) (flipAt y v) ^ a) *
          (cylMass P x C' y ^ (1 - a) * g y) := by ring
    _ = _ := by rw [he]; ring

theorem renyiGapW_term_nonneg (hP : ∀ x y, 0 < P x y) (x : Config V) (a : ℝ) (C' C : Finset V)
    {g : Config V → ℝ} (hg0 : ∀ y, 0 ≤ g y) (y : Config V) :
    0 ≤ cylMass P x C y ^ a * cylMass P x C' y ^ (1 - a) * g y :=
  mul_nonneg (mul_nonneg (rpow_nonneg (cylMass_pos hP x C y).le _)
    (rpow_nonneg (cylMass_pos hP x C' y).le _)) (hg0 y)

/-- Weighted power sums of order `α ≥ 1`, one site. -/
theorem renyiGapW_step_le (hP : ∀ x y, 0 < P x y) {η : ℝ} (hη : NoiseBound η P) (hη0 : 0 ≤ η)
    (hη2 : η ≤ 1 / 2) {a : ℝ} (ha : 1 ≤ a) (x : Config V) {C' C : Finset V} (hC : C' ⊆ C)
    {v : V} (hv : v ∉ C) {g : Config V → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hg : ∀ y y', Agree C' y y' → g y = g y') :
    2 * renyiGapW P x a C' (insert v C) g ≤ (η ^ a + (1 - η) ^ a) * renyiGapW P x a C' C g := by
  unfold renyiGapW
  rw [two_mul_sum_eq v, mul_sum]
  refine sum_le_sum fun y _ => ?_
  obtain ⟨t, ht1, ht2, he⟩ := renyiGapW_pair hP hη x hC hv a hg y
  rw [he]
  exact mul_le_mul_of_nonneg_right (rpow_add_rpow_le ha hη0 hη2 ht1 ht2)
    (renyiGapW_term_nonneg hP x a C' C hg0 y)

/-- Weighted power sums of order `α ≤ 1`, one site. -/
theorem renyiGapW_step_ge (hP : ∀ x y, 0 < P x y) {η : ℝ} (hη : NoiseBound η P) (hη0 : 0 ≤ η)
    (hη2 : η ≤ 1 / 2) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (x : Config V) {C' C : Finset V}
    (hC : C' ⊆ C) {v : V} (hv : v ∉ C) {g : Config V → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hg : ∀ y y', Agree C' y y' → g y = g y') :
    (η ^ a + (1 - η) ^ a) * renyiGapW P x a C' C g ≤ 2 * renyiGapW P x a C' (insert v C) g := by
  unfold renyiGapW
  rw [two_mul_sum_eq v, mul_sum]
  refine sum_le_sum fun y _ => ?_
  obtain ⟨t, ht1, ht2, he⟩ := renyiGapW_pair hP hη x hC hv a hg y
  rw [he]
  exact mul_le_mul_of_nonneg_right (le_rpow_add_rpow ha0 ha hη0 hη2 ht1 ht2)
    (renyiGapW_term_nonneg hP x a C' C hg0 y)

/-- **Weighted power sums of order `α ≥ 1`**: for a weight `g ≥ 0` depending only on `y_{C'}`,
`2^{|D|} ∑_y c_{C'∪D}^α c_{C'}^{1-α} g ≤ (η^α + (1-η)^α)^{|D|} ∑_y c_{C'} g`. -/
theorem renyiGapW_le (hP : ∀ x y, 0 < P x y) {η : ℝ} (hη : NoiseBound η P) (hη0 : 0 ≤ η)
    (hη2 : η ≤ 1 / 2) {a : ℝ} (ha : 1 ≤ a) (x : Config V) (C' : Finset V) {D : Finset V}
    (hD : Disjoint C' D) {g : Config V → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hg : ∀ y y', Agree C' y y' → g y = g y') :
    2 ^ #D * renyiGapW P x a C' (C' ∪ D) g ≤
      (η ^ a + (1 - η) ^ a) ^ #D * ∑ y, cylMass P x C' y * g y := by
  induction D using Finset.induction_on with
  | empty => simp [renyiGapW_self hP]
  | insert v D hvD ih =>
    have hD' : Disjoint C' D := disjoint_of_subset_right (subset_insert v D) hD
    have hvC' : v ∉ C' := fun h => disjoint_left.1 hD h (mem_insert_self v D)
    have hv : v ∉ C' ∪ D := by simp [hvC', hvD]
    have hK : 0 ≤ η ^ a + (1 - η) ^ a := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    have step := renyiGapW_step_le hP hη hη0 hη2 ha x subset_union_left hv hg0 hg
    have IH := ih hD'
    have h2 : (0 : ℝ) ≤ 2 ^ #D := by positivity
    rw [union_insert, card_insert_of_notMem hvD, pow_succ, pow_succ]
    calc 2 ^ #D * 2 * renyiGapW P x a C' (insert v (C' ∪ D)) g
        = 2 ^ #D * (2 * renyiGapW P x a C' (insert v (C' ∪ D)) g) := by ring
      _ ≤ 2 ^ #D * ((η ^ a + (1 - η) ^ a) * renyiGapW P x a C' (C' ∪ D) g) :=
          mul_le_mul_of_nonneg_left step h2
      _ = (η ^ a + (1 - η) ^ a) * (2 ^ #D * renyiGapW P x a C' (C' ∪ D) g) := by ring
      _ ≤ (η ^ a + (1 - η) ^ a) *
            ((η ^ a + (1 - η) ^ a) ^ #D * ∑ y, cylMass P x C' y * g y) :=
          mul_le_mul_of_nonneg_left IH hK
      _ = _ := by ring

/-- **Weighted power sums of order `α ≤ 1`**: the reverse inequality. -/
theorem le_renyiGapW (hP : ∀ x y, 0 < P x y) {η : ℝ} (hη : NoiseBound η P) (hη0 : 0 ≤ η)
    (hη2 : η ≤ 1 / 2) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (x : Config V) (C' : Finset V)
    {D : Finset V} (hD : Disjoint C' D) {g : Config V → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hg : ∀ y y', Agree C' y y' → g y = g y') :
    (η ^ a + (1 - η) ^ a) ^ #D * ∑ y, cylMass P x C' y * g y ≤
      2 ^ #D * renyiGapW P x a C' (C' ∪ D) g := by
  induction D using Finset.induction_on with
  | empty => simp [renyiGapW_self hP]
  | insert v D hvD ih =>
    have hD' : Disjoint C' D := disjoint_of_subset_right (subset_insert v D) hD
    have hvC' : v ∉ C' := fun h => disjoint_left.1 hD h (mem_insert_self v D)
    have hv : v ∉ C' ∪ D := by simp [hvC', hvD]
    have hK : 0 ≤ η ^ a + (1 - η) ^ a := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    have step := renyiGapW_step_ge hP hη hη0 hη2 ha0 ha x subset_union_left hv hg0 hg
    have IH := ih hD'
    have h2 : (0 : ℝ) ≤ 2 ^ #D := by positivity
    rw [union_insert, card_insert_of_notMem hvD, pow_succ, pow_succ]
    calc (η ^ a + (1 - η) ^ a) ^ #D * (η ^ a + (1 - η) ^ a) * ∑ y, cylMass P x C' y * g y
        = (η ^ a + (1 - η) ^ a) *
            ((η ^ a + (1 - η) ^ a) ^ #D * ∑ y, cylMass P x C' y * g y) := by ring
      _ ≤ (η ^ a + (1 - η) ^ a) * (2 ^ #D * renyiGapW P x a C' (C' ∪ D) g) :=
          mul_le_mul_of_nonneg_left IH hK
      _ = 2 ^ #D * ((η ^ a + (1 - η) ^ a) * renyiGapW P x a C' (C' ∪ D) g) := by ring
      _ ≤ 2 ^ #D * (2 * renyiGapW P x a C' (insert v (C' ∪ D)) g) :=
          mul_le_mul_of_nonneg_left step h2
      _ = _ := by ring

end Chain

/-! ## Lemma 4 -/

section Extend

variable {V : Type} [Fintype V] [DecidableEq V] {P : Config V → Config V → ℝ} {p : ℝ}
  {q : Config V → ℝ}

/-- `Q_{x,I} ⊗ U_M`: a function `q` of the outputs on `I` extended by the uniform law on
`M = Iᶜ`, `Q(y) = 2^{-|Iᶜ|} q(y)`. -/
def extPred (I : Finset V) (q : Config V → ℝ) (y : Config V) : ℝ := ((2 : ℝ) ^ #Iᶜ)⁻¹ * q y

theorem keptPred_eq_extPred (P : Config V → Config V → ℝ) (I : Finset V) (x : Config V) :
    Moment.keptPred P I x = extPred I (cylMass P x I) := rfl

/-- The arithmetic of the orders `α ∉ {1, ∞}` in Lemma 4. -/
theorem extend_arith {a m lA lB lK : ℝ} (ha1 : a ≠ 1)
    (h : (a - 1) * (lA + m - lB - m * lK) ≤ 0) :
    (a - 1)⁻¹ * ((1 - a) * -m + lA) ≤ (a - 1)⁻¹ * (-m + lB) + (1 - lK / (1 - a)) * m := by
  have hd : a - 1 ≠ 0 := sub_ne_zero.2 ha1
  have hd' : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1)
  have e : (a - 1)⁻¹ * ((1 - a) * -m + lA) - ((a - 1)⁻¹ * (-m + lB) + (1 - lK / (1 - a)) * m) =
      (a - 1) * (lA + m - lB - m * lK) / (a - 1) ^ 2 := by
    field_simp
    ring
  have : (a - 1) * (lA + m - lB - m * lK) / (a - 1) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
  linarith

/-- The two power sums of Lemma 4 at a real order `a`: the factor `2^{-|Iᶜ|}` comes out. -/
theorem extend_powSums (hP0 : ∀ x y, 0 ≤ P x y) (hq0 : ∀ y, 0 < q y) (I : Finset V)
    (x : Config V) (a : ℝ) :
    powSum a (P x) (extPred I q) =
        ((2 : ℝ) ^ #Iᶜ)⁻¹ ^ (1 - a) * ∑ y, P x y ^ a * q y ^ (1 - a) ∧
      powSum a (Moment.keptPred P I x) (extPred I q) =
        ((2 : ℝ) ^ #Iᶜ)⁻¹ * ∑ y, cylMass P x I y ^ a * q y ^ (1 - a) := by
  have hs : (0 : ℝ) < ((2 : ℝ) ^ #Iᶜ)⁻¹ := by positivity
  constructor
  · unfold powSum extPred
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_rpow hs.le (hq0 y).le]
    ring
  · unfold powSum Moment.keptPred extPred
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hc : 0 ≤ cylMass P x I y := by
      unfold cylMass
      exact sum_nonneg fun z _ => by split_ifs; exacts [hP0 x z, le_rfl]
    have hss : ((2 : ℝ) ^ #Iᶜ)⁻¹ ^ a * ((2 : ℝ) ^ #Iᶜ)⁻¹ ^ (1 - a) = ((2 : ℝ) ^ #Iᶜ)⁻¹ := by
      rw [← rpow_add hs, add_sub_cancel, rpow_one]
    rw [mul_rpow hs.le hc, mul_rpow hs.le (hq0 y).le]
    calc ((2 : ℝ) ^ #Iᶜ)⁻¹ ^ a * cylMass P x I y ^ a *
          (((2 : ℝ) ^ #Iᶜ)⁻¹ ^ (1 - a) * q y ^ (1 - a))
        = (((2 : ℝ) ^ #Iᶜ)⁻¹ ^ a * ((2 : ℝ) ^ #Iᶜ)⁻¹ ^ (1 - a)) *
            (cylMass P x I y ^ a * q y ^ (1 - a)) := by ring
      _ = _ := by rw [hss]

/-- Lemma 4 conditions on `y_I` with the weight `g = (q / c_I)^{1-a}`. -/
theorem extend_gap (hP : ∀ x y, 0 < P x y) (hq0 : ∀ y, 0 < q y) (I : Finset V) (x : Config V)
    (a : ℝ) :
    renyiGapW P x a I (I ∪ Iᶜ) (fun y => (q y / cylMass P x I y) ^ (1 - a)) =
        ∑ y, P x y ^ a * q y ^ (1 - a) ∧
      ∑ y, cylMass P x I y * (q y / cylMass P x I y) ^ (1 - a) =
        ∑ y, cylMass P x I y ^ a * q y ^ (1 - a) := by
  have hcyl : ∀ y, 0 < cylMass P x I y := cylMass_pos hP x I
  constructor
  · unfold renyiGapW
    rw [union_compl]
    refine sum_congr rfl fun y _ => ?_
    have e : cylMass P x I y * (q y / cylMass P x I y) = q y := by
      field_simp [(hcyl y).ne']
    rw [cylMass_univ, mul_assoc, ← mul_rpow (hcyl y).le (div_pos (hq0 y) (hcyl y)).le, e]
  · refine sum_congr rfl fun y _ => ?_
    have hc := hcyl y
    have hc' : 0 < cylMass P x I y ^ (1 - a) := rpow_pos_of_pos hc _
    have hadd : cylMass P x I y ^ a * cylMass P x I y ^ (1 - a) = cylMass P x I y := by
      rw [← rpow_add hc, add_sub_cancel, rpow_one]
    calc cylMass P x I y * (q y / cylMass P x I y) ^ (1 - a)
        = (cylMass P x I y ^ a * cylMass P x I y ^ (1 - a)) *
            (q y ^ (1 - a) / cylMass P x I y ^ (1 - a)) := by
          rw [hadd, div_rpow (hq0 y).le hc.le]
      _ = cylMass P x I y ^ a * q y ^ (1 - a) := by
          field_simp

/-- **Lemma 4 (extend).** For a positive kernel with the noise floor `p`, a positive function `q`
of `y_I` and `Q = 2^{-|Iᶜ|} q`: `D_α(P_x ‖ Q) ≤ D_α(P_{x,I} ⊗ U_M ‖ Q) + C_α |M|` for every order
`0 < α ≤ ∞`, with `M = Iᶜ`. -/
theorem renyiDiv_extPred_le (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1)
    (hη : NoiseBound p P) (hp0 : 0 < p) (hp : p ≤ 1 / 2) (I : Finset V)
    (hq0 : ∀ y, 0 < q y) (hq : ∀ y y', Agree I y y' → q y = q y') {α : ℝ≥0∞} (hα : α ≠ 0)
    (x : Config V) :
    renyiDiv α (P x) (extPred I q) ≤
      renyiDiv α (Moment.keptPred P I x) (extPred I q) + ENNReal.ofReal (capAlpha α p * #Iᶜ) := by
  set m := #Iᶜ with hm
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hcyl : ∀ y, 0 < cylMass P x I y := cylMass_pos hP x I
  have hQ : ∀ y, 0 < extPred I q y := fun y => mul_pos (inv_pos.2 h2) (hq0 y)
  obtain ⟨hKpos, hKsum, hkl, hmax, -⟩ := Moment.keptPred_spec hP hsum hη hp0 hp I
  have hPlaw : IsLaw (P x) := ⟨fun y => (hP x y).le, hsum x⟩
  have hKlaw : IsLaw (Moment.keptPred P I x) := ⟨fun y => (hKpos x y).le, hKsum x⟩
  rw [renyiDiv_eq_ofReal hPlaw (fun y => (hQ y).le) (fun y _ => hQ y),
    renyiDiv_eq_ofReal hKlaw (fun y => (hQ y).le) (fun y _ => hQ y)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  -- the ratio `K / Q` depends only on `y_I`
  have hKQ : ∀ y, Moment.keptPred P I x y / extPred I q y = cylMass P x I y / q y := by
    intro y
    simp only [Moment.keptPred, extPred]
    rw [mul_div_mul_left _ _ (inv_pos.2 h2).ne']
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · -- order `∞`
    rw [renyiDivReal_top, renyiDivReal_top, capAlpha_top hp]
    obtain ⟨y, hy⟩ := Predict.exists_iSup_eq fun z => P x z / extPred I q z
    rw [hy]
    have hsplit : P x y / extPred I q y =
        P x y / Moment.keptPred P I x y * (Moment.keptPred P I x y / extPred I q y) := by
      rw [div_mul_div_cancel₀ (hKpos x y).ne']
    have h1 := Upper.maxDiv_le_iff.1 (hmax x) y
    have h3 : logb 2 (Moment.keptPred P I x y / extPred I q y) ≤
        logb 2 (⨆ z, Moment.keptPred P I x z / extPred I q z) :=
      logb_le_logb_of_le (by norm_num) (div_pos (hKpos x y) (hQ y))
        (le_ciSup (Finite.bddAbove_range fun z => Moment.keptPred P I x z / extPred I q z) y)
    rw [hsplit, logb_mul (div_pos (hP x y) (hKpos x y)).ne' (div_pos (hKpos x y) (hQ y)).ne']
    unfold Upper.capInf at h1
    linarith
  · -- order `1`
    rw [renyiDivReal_one, renyiDivReal_one, capAlpha_one_eq_capOne]
    have hsplit : ∀ y, P x y * logb 2 (P x y / extPred I q y) =
        P x y * logb 2 (P x y / Moment.keptPred P I x y) +
          P x y * logb 2 (Moment.keptPred P I x y / extPred I q y) := by
      intro y
      rw [← mul_add, ← logb_mul (div_pos (hP x y) (hKpos x y)).ne'
        (div_pos (hKpos x y) (hQ y)).ne', div_mul_div_cancel₀ (hKpos x y).ne']
    have hloc : ∀ y y', Agree I y y' → logb 2 (Moment.keptPred P I x y / extPred I q y) =
        logb 2 (Moment.keptPred P I x y' / extPred I q y') := by
      intro y y' h
      rw [hKQ, hKQ, cylMass_congr h, hq y y' h]
    have hmid : ∑ y, P x y * logb 2 (Moment.keptPred P I x y / extPred I q y) =
        ∑ y, Moment.keptPred P I x y * logb 2 (Moment.keptPred P I x y / extPred I q y) := by
      rw [sum_kernel_mul_local x I hloc, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [Moment.keptPred]
      ring
    rw [sum_congr rfl fun y _ => hsplit y, sum_add_distrib, hmid]
    have h1 := hkl x
    unfold klDiv at h1
    linarith
  all_goals
    have ha1' : a ≠ 1 := by first | exact ha1.ne | exact ha1.ne'
    obtain ⟨e1, e2⟩ := extend_powSums (fun x y => (hP x y).le) hq0 I x a
    obtain ⟨g1, g2⟩ := extend_gap hP hq0 I x a
    have hg0 : ∀ y, 0 ≤ (q y / cylMass P x I y) ^ (1 - a) :=
      fun y => rpow_nonneg (div_pos (hq0 y) (hcyl y)).le _
    have hgl : ∀ y y', Agree I y y' →
        (q y / cylMass P x I y) ^ (1 - a) = (q y' / cylMass P x I y') ^ (1 - a) := by
      intro y y' h
      rw [hq y y' h, cylMass_congr h]
    have hA : 0 < ∑ y, P x y ^ a * q y ^ (1 - a) := sum_pos (fun y _ =>
      mul_pos (rpow_pos_of_pos (hP x y) _) (rpow_pos_of_pos (hq0 y) _)) univ_nonempty
    have hB : 0 < ∑ y, cylMass P x I y ^ a * q y ^ (1 - a) := sum_pos (fun y _ =>
      mul_pos (rpow_pos_of_pos (hcyl y) _) (rpow_pos_of_pos (hq0 y) _)) univ_nonempty
    have hK : 0 < p ^ a + (1 - p) ^ a :=
      add_pos (rpow_pos_of_pos hp0 _) (rpow_pos_of_pos (by linarith) _)
    have hs : logb 2 ((2 : ℝ) ^ m)⁻¹ = -m := by
      rw [logb_inv, logb_pow, logb_self_eq_one (by norm_num), mul_one]
    have hlA : logb 2 ((2 : ℝ) ^ m * ∑ y, P x y ^ a * q y ^ (1 - a)) =
        m + logb 2 (∑ y, P x y ^ a * q y ^ (1 - a)) := by
      rw [logb_mul h2.ne' hA.ne', logb_pow, logb_self_eq_one (by norm_num), mul_one]
    have hlB : logb 2 ((p ^ a + (1 - p) ^ a) ^ m * ∑ y, cylMass P x I y ^ a * q y ^ (1 - a)) =
        m * logb 2 (p ^ a + (1 - p) ^ a) + logb 2 (∑ y, cylMass P x I y ^ a * q y ^ (1 - a)) := by
      rw [logb_mul (pow_pos hK _).ne' hB.ne', logb_pow]
    rw [renyiDivReal_ofReal (by linarith) ha1', renyiDivReal_ofReal (by linarith) ha1',
      capAlpha_ofReal_eq (by linarith) ha1', e1, e2,
      logb_mul (rpow_pos_of_pos (inv_pos.2 h2) _).ne' hA.ne',
      logb_rpow_eq_mul_logb_of_pos (inv_pos.2 h2), logb_mul (inv_pos.2 h2).ne' hB.ne', hs]
    refine extend_arith ha1' ?_
  · -- orders `0 < α < 1`
    have hc := le_renyiGapW hP hη hp0.le hp ha0.le ha1.le x I
      (disjoint_compl_right : Disjoint I Iᶜ) hg0 hgl
    rw [g1, g2, ← hm] at hc
    have hl := logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos (pow_pos hK _) hB) hc
    rw [hlA, hlB] at hl
    nlinarith
  · -- orders `α > 1`
    have hc := renyiGapW_le hP hη hp0.le hp ha1.le x I
      (disjoint_compl_right : Disjoint I Iᶜ) hg0 hgl
    rw [g1, g2, ← hm] at hc
    have hl := logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos h2 hA) hc
    rw [hlA, hlB] at hl
    nlinarith

end Extend

/-! ## The product of the marginals of the interiors -/

section Product

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : ℕ) (c : V → V)
  (L : Finset V)

/-- `∏_{j ∈ L} P_{x,I_j}(y_{I_j})`: the product of the laws of the interiors with labels in
`L`. -/
def prodCyl (P : Config V → Config V → ℝ) (x y : Config V) : ℝ :=
  ∏ j ∈ L, cylMass P x (interior G R c j) y

/-- The predictor `Q_x = (⊗_{j ∈ L} P_{x,I_j}) ⊗ U_M` with `I = ⋃_{j ∈ L} I_j` and `M = Iᶜ`. -/
def prodPred (P : Config V → Config V → ℝ) (x : Config V) : Config V → ℝ :=
  extPred (L.biUnion (interior G R c)) (prodCyl G R c L P x)

/-- Sums of a function of the readings of the interiors that vanishes off their range. -/
theorem sum_readL (F : ({i // i ∈ L} → Config V) → ℝ)
    (hF : ∀ z, (∀ y, readL G R c L y ≠ z) → F z = 0) :
    ∑ y, F (readL G R c L y) = 2 ^ #(L.biUnion (interior G R c))ᶜ * ∑ z, F z := by
  have per : ∀ z, 2 ^ #(L.biUnion (interior G R c))ᶜ * F z =
      ∑ y, if readL G R c L y = z then F z else 0 := by
    intro z
    by_cases hz : ∃ y₀, readL G R c L y₀ = z
    · obtain ⟨y₀, rfl⟩ := hz
      rw [← sum_agree_one _ y₀, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      have hiff : Agree (L.biUnion (interior G R c)) y₀ y ↔
          readL G R c L y = readL G R c L y₀ := by
        rw [readL_eq_iff]
        exact ⟨Agree.symm, Agree.symm⟩
      by_cases h : readL G R c L y = readL G R c L y₀
      · simp [h, hiff.2 h]
      · have h' : ¬Agree (L.biUnion (interior G R c)) y₀ y := fun h' => h (hiff.1 h')
        simp [h, h']
    · push Not at hz
      simp [hF z hz]
  rw [mul_sum, sum_congr rfl fun z _ => per z, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp

variable (P : Config V → Config V → ℝ) (x : Config V)

theorem prodCyl_eq (y : Config V) :
    prodCyl G R c L P x y =
      prodLaw (fun i : {i // i ∈ L} => pushLaw (restr (interior G R c i)) (P x))
        (readL G R c L y) := by
  unfold prodCyl prodLaw readL
  rw [← prod_coe_sort L]
  exact prod_congr rfl fun i _ => (pushLaw_restr P x _ y).symm

/-- The product of the marginals vanishes off the range of the readings. -/
theorem prodLaw_restr_eq_zero (μ : Config V → ℝ) (z : {i // i ∈ L} → Config V)
    (hz : ∀ y, readL G R c L y ≠ z) :
    prodLaw (fun i : {i // i ∈ L} => pushLaw (restr (interior G R c i)) μ) z = 0 := by
  by_cases h : ∀ i : {i // i ∈ L}, ∃ y, restr (interior G R c i) y = z i
  · obtain ⟨y, hy⟩ := exists_readL G R c L h
    exact absurd hy (hz y)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    unfold prodLaw
    refine prod_eq_zero (mem_univ i) ?_
    unfold pushLaw
    exact sum_eq_zero fun y hy => absurd (mem_filter.1 hy).2 (hi y)

theorem sum_prodCyl (hP : IsLaw (P x)) :
    ∑ y, prodCyl G R c L P x y = 2 ^ #(L.biUnion (interior G R c))ᶜ := by
  simp only [prodCyl_eq]
  rw [sum_readL G R c L (prodLaw fun i : {i // i ∈ L} => pushLaw (restr (interior G R c i)) (P x))
    (prodLaw_restr_eq_zero G R c L (P x)),
    (prodLaw_isLaw fun i => pushLaw_isLaw hP _).sum_eq_one, mul_one]

theorem prodCyl_congr {y y' : Config V} (h : Agree (L.biUnion (interior G R c)) y y') :
    prodCyl G R c L P x y = prodCyl G R c L P x y' := by
  unfold prodCyl
  exact prod_congr rfl fun j hj => cylMass_congr ((agree_biUnion_iff c).1 h j hj)

theorem prodCyl_pos (hP : ∀ x y, 0 < P x y) (y : Config V) : 0 < prodCyl G R c L P x y :=
  prod_pos fun _ _ => cylMass_pos hP x _ y

/-- The predictor `(⊗_{j ∈ L} P_{x,I_j}) ⊗ U_M` is a positive law. -/
theorem prodPred_isLaw (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1) :
    (∀ y, 0 < prodPred G R c L P x y) ∧ IsLaw (prodPred G R c L P x) := by
  have h2 : (0 : ℝ) < 2 ^ #(L.biUnion (interior G R c))ᶜ := by positivity
  have hpos : ∀ y, 0 < prodPred G R c L P x y := fun y =>
    mul_pos (inv_pos.2 h2) (prodCyl_pos G R c L P x hP y)
  refine ⟨hpos, ⟨fun y => (hpos y).le, ?_⟩⟩
  unfold prodPred extPred
  rw [← mul_sum, sum_prodCyl G R c L P x ⟨fun y => (hP x y).le, hsum x⟩, inv_mul_cancel₀ h2.ne']

variable {G R c L P} {N : ℕ} {w : Fin N → ℝ} {T : Fin N → LocalDynamics G R}

/-- **The bound on every draw** for the interiors: under `⌊b⌋` shared fair bits,
`P_{x,I}(y_I) ≤ 2^{(r-1)_+ ⌊b⌋} ∏_{j ∈ L} P_{x,I_j}(y_{I_j})` with `r = #L`. -/
theorem cylMass_le_prodCyl (hw : IsLaw w) {b : ℝ} (hB : bitBudget b N w)
    (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (y : Config V) :
    cylMass P x (L.biUnion (interior G R c)) y ≤
      2 ^ (((#L - 1 : ℕ) : ℝ) * ⌊b⌋₊) * prodCyl G R c L P x y := by
  have h := mixLaw_le_margProd hw (compLawL_isLaw G R c L T x) (bitBudget_atom hB)
    (readL G R c L y)
  rw [Fintype.card_coe] at h
  have hm : margProd w (compLawL G R c L T x) =
      prodLaw fun i : {i // i ∈ L} => pushLaw (restr (interior G R c i)) (P x) := by
    unfold margProd
    congr 1
    funext i
    exact (pushLaw_restr_mixL hPdef x i).symm
  rw [← pushLaw_readL G R c L P x y, pushLaw_readL_mix hPdef, prodCyl_eq]
  rwa [hm] at h

theorem keptPred_le_prodPred (hw : IsLaw w) {b : ℝ} (hB : bitBudget b N w)
    (hPdef : ∀ x y, P x y = ∑ s, w s * (T s).kernel x y) (y : Config V) :
    Moment.keptPred P (L.biUnion (interior G R c)) x y ≤
      2 ^ (((#L - 1 : ℕ) : ℝ) * ⌊b⌋₊) * prodPred G R c L P x y := by
  unfold Moment.keptPred prodPred extPred
  have hs : (0 : ℝ) ≤ ((2 : ℝ) ^ #(L.biUnion (interior G R c))ᶜ)⁻¹ := by positivity
  calc ((2 : ℝ) ^ #(L.biUnion (interior G R c))ᶜ)⁻¹ * cylMass P x (L.biUnion (interior G R c)) y
      ≤ ((2 : ℝ) ^ #(L.biUnion (interior G R c))ᶜ)⁻¹ *
          (2 ^ (((#L - 1 : ℕ) : ℝ) * ⌊b⌋₊) * prodCyl G R c L P x y) :=
        mul_le_mul_of_nonneg_left (cylMass_le_prodCyl x hw hB hPdef y) hs
    _ = _ := by ring

variable {p : ℝ} {ρ : Config V → ℝ}

/-- **Prediction from the product of the marginals.** For every shared system under `⌊b⌋` fair
bits and every set `L` of labels, with `I = ⋃_{j ∈ L} I_j` and `M = Iᶜ`:
`D_α(P_x ‖ (⊗_{j ∈ L} P_{x,I_j}) ⊗ U_M) ≤ C_α |M| + (#L - 1)_+ ⌊b⌋` for every `0 < α ≤ ∞`. -/
theorem renyiDiv_prodPred_le (hp0 : 0 < p) (hp : p < 1 / 2) {b : ℝ}
    (h : IsSharedSystem G R p (bitBudget b) P ρ) (L : Finset V) {α : ℝ≥0∞} (hα : α ≠ 0) :
    IsLaw (prodPred G R c L P x) ∧
      renyiDiv α (P x) (prodPred G R c L P x) ≤
        ENNReal.ofReal (capAlpha α p * #(L.biUnion (interior G R c))ᶜ +
          ((#L - 1 : ℕ) : ℝ) * ⌊b⌋₊) := by
  obtain ⟨N, w, T, hw, hB, hPdef, hη, -⟩ := exists_mix_of_shared h hp.le
  have hP := h.pos hp0 (by linarith)
  have hsum := h.row.2
  obtain ⟨-, hQ⟩ := prodPred_isLaw G R c L P x hP hsum
  refine ⟨hQ, ?_⟩
  set I := L.biUnion (interior G R c) with hI
  have h4 := renyiDiv_extPred_le hP hsum hη hp0 hp.le I (q := prodCyl G R c L P x)
    (prodCyl_pos G R c L P x hP) (fun y y' hyy => prodCyl_congr G R c L P x hyy) hα x
  obtain ⟨hKpos, hKsum, -⟩ := Moment.keptPred_spec hP hsum hη hp0 hp.le I
  have hdom := renyiDiv_le_of_le_mul ⟨fun y => (hKpos x y).le, hKsum x⟩ hQ.nonneg
    (by positivity) (keptPred_le_prodPred x hw hB hPdef) hα
  rw [logb_rpow (by norm_num) (by norm_num)] at hdom
  have hCm : 0 ≤ capAlpha α p * #Iᶜ :=
    mul_nonneg (capAlpha_nonneg hp0.le (by linarith) hα) (Nat.cast_nonneg _)
  calc renyiDiv α (P x) (prodPred G R c L P x)
      ≤ renyiDiv α (Moment.keptPred P I x) (prodPred G R c L P x) +
          ENNReal.ofReal (capAlpha α p * #Iᶜ) := h4
    _ ≤ ENNReal.ofReal (((#L - 1 : ℕ) : ℝ) * ⌊b⌋₊) + ENNReal.ofReal (capAlpha α p * #Iᶜ) :=
        add_le_add hdom le_rfl
    _ = _ := by rw [add_comm, ENNReal.ofReal_add hCm (by positivity)]

variable (G R c L) in
/-- The predictor computed from the panels `D`: `Q_x(y) = 2^{-|M|} ∏_{j ∈ L} P_{x,I_j}(y_{I_j})`,
each factor read from the panel of its block (`pData`). -/
def panelPred (D : LocalData V) (x y : Config V) : ℝ :=
  extPred (L.biUnion (interior G R c)) (fun y => ∏ j ∈ L, pData G R c D j x y) y

/-- On the panels of a shared system, the predictor is `(⊗_{j ∈ L} P_{x,I_j}) ⊗ U_M`, for labels
of removed blocks of width at most the panel width. -/
theorem panelPred_localData [DecidableRel G.Adj] {a : ℝ} {k : ℕ} {S : Finset V}
    (hrem : IsRemoval G a k c S) (hL : L ⊆ smallLabels c S) (hp0 : 0 < p) (hp : p < 1 / 2)
    {B : SignalBudget} (h : IsSharedSystem G R p B P ρ) :
    panelPred G R c L (localData k P ρ) x = prodPred G R c L P x := by
  obtain ⟨N, w, T, hw, -, hPdef, -, hρ⟩ := exists_mix_of_shared h hp.le
  funext y
  simp only [panelPred, prodPred, prodCyl, extPred]
  congr 1
  exact prod_congr rfl fun j hj =>
    pData_localData_mix hrem hw hPdef hρ (h.pos hp0 (by linarith)) (hL hj) x y

end Product

/-! ## Prediction on one graph -/

section OneGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R k : ℕ} {p : ℝ}

/-- **Ignoring the signal.** Systems of model (1) are shared systems with a constant signal, so
under every budget allowing a constant signal the risk is at least `P_{α,R,k}(G)` of model (1). -/
theorem predRK_le_predSh_of [Nonempty V] {B : SignalBudget} (hB1 : B 1 pointLaw) {α : ℝ≥0∞}
    (hα : α ≠ 0) : predRK G p R k α ≤ predSh G p B R k α := by
  unfold predRK predSh
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (Moment.predRisk_shared_le_one hα k)) ?_
  unfold predRisk
  exact minimaxRisk_mono fun s hs => isSharedSystem_of_isFlipSystem hs hB1

/-- **Prediction on one graph under fair bits.** Under the budget of `⌊b⌋` shared fair bits, for
`k ≥ 1`, `a ≥ 0` and every order `0 < α ≤ ∞`:
`P_{α,R,k}(G) ≤ C_α (s_{a,k}(G) + 2 (D+1)^R a) + 2 ⌊b⌋ / k`. -/
theorem predSh_le_bits [Nonempty V] [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D)
    (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {α : ℝ≥0∞} (hα : α ≠ 0) (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    predSh G p (bitBudget b) R k α ≤
      capAlpha α p * (sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a) + 2 * ⌊b⌋₊ / k := by
  obtain ⟨c, S, hrem, -, hr, hM⟩ := lemma2_merged (R := R) hD ha hk
  set L := keptLabels c S with hLdef
  have hI : L.biUnion (interior G R c) = keptInterior G R c S := (keptInterior_eq G R).symm
  set X := sAK G a k + 2 * ((D : ℝ) + 1) ^ R * a with hX
  set Y := capAlpha α p * X + 2 * ⌊b⌋₊ / k with hY
  have hXnn : 0 ≤ X := add_nonneg (sAK_nonneg (G := G) a k) (by positivity)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcα := capAlpha_nonneg hp0.le (by linarith : p ≤ 1) hα
  have hYnn : 0 ≤ Y := by positivity
  have hdiv : ∀ P ρ, IsSharedSystem G R p (bitBudget b) P ρ → ∀ x,
      IsLaw (panelPred G R c L (localData k P ρ) x) ∧
        renyiDiv α (P x) (panelPred G R c L (localData k P ρ) x) ≤
          ENNReal.ofReal (Y * Fintype.card V) := by
    intro P ρ hsys x
    rw [panelPred_localData x hrem keptLabels_subset hp0 hp hsys]
    obtain ⟨hlaw, hle⟩ := renyiDiv_prodPred_le x hp0 hp hsys L hα
    refine ⟨hlaw, hle.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [hI]
    have h1 : capAlpha α p * (#(keptInterior G R c S)ᶜ : ℕ) ≤
        capAlpha α p * (X * Fintype.card V) := mul_le_mul_of_nonneg_left hM hcα
    have h2 : ((#L - 1 : ℕ) : ℝ) * ⌊b⌋₊ ≤ 2 * Fintype.card V / k * ⌊b⌋₊ :=
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
    have e : Y * Fintype.card V =
        capAlpha α p * (X * Fintype.card V) + 2 * Fintype.card V / k * ⌊b⌋₊ := by
      rw [hY]
      field_simp
    rw [e]
    exact add_le_add h1 h2
  have h := predRisk_le_of_predictor (k := k) (α := α)
    (C := IsSharedSystem G R p (bitBudget b)) _ hdiv
  have h' : ENNReal.ofReal (Y * Fintype.card V) / Fintype.card V = ENNReal.ofReal Y := by
    rw [ENNReal.ofReal_mul hYnn, ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
  rw [h'] at h
  unfold predSh
  exact ENNReal.toReal_le_of_le_ofReal hYnn h

end OneGraph

/-! ## The limit -/

section Limit

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj] {D : ℕ}
  {p : ℝ}

/-- **Theorem 1, first row, column "Fair bits".** For a family of graphs of maximum degree at
most `D`, `0 < p < 1/2`, every order `0 < α ≤ ∞`, and `⌊b_k⌋` shared fair bits per step with
`b_k ≥ 0` and `b_k = o(k)`: `sup_R limsup_k sup_G P_{α,R,k}(G) = C_α θ(𝒢)` (as least upper bounds
over `R`), and the same with `liminf`. -/
theorem theorem1_prediction_bits (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    {α : ℝ≥0∞} (hα : α ≠ 0) {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hbo : b =o[atTop] fun k => (k : ℝ)) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        predSh (G i) p (bitBudget (b k)) R k α) atTop) (capAlpha α p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        predSh (G i) p (bitBudget (b k)) R k α) atTop) (capAlpha α p * theta G) := by
  obtain ⟨⟨l, hl, hlub⟩, -⟩ := Cap.theorem7_prediction hD hp0 hp hα
  have hanti : ∀ R, Antitone fun k => familySup fun i => predRK (G i) p R k α :=
    fun R k k' hk => familySup_le (familySup_nonneg fun i => predRK_nonneg) fun i =>
      (predRK_anti hα hk).trans (le_familySup (fun i => predRK_le_one hα) i)
  refine isLUB_limsup_of_bounds hlub (fun R k => ?_)
    (fun R k => familySup_nonneg fun i => Moment.predSh_nonneg)
    (fun R k => familySup_le zero_le_one fun i => Moment.predSh_le_one hα)
    (eventually_familySup_le (D := D) (capAlpha_nonneg hp0.le (by linarith) hα) hbo
      fun R k hk a ha i => (predSh_le_bits (hD i) hk ha.le (b k) hα hp0 hp).trans ?_)
  · exact ((hanti R).le_of_tendsto (hl R) k).trans (familySup_le
      (familySup_nonneg fun i => Moment.predSh_nonneg) fun i =>
        (predRK_le_predSh_of bitBudget_one hα).trans
          (le_familySup (fun i => Moment.predSh_le_one hα) i))
  · have := Nat.floor_le (hb0 k)
    gcongr

end Limit

end Irrev.Share.Limit
