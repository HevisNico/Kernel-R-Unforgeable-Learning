import IrrevBridgeLocalEntropy
import IrrevCapUpperConst

/-! # The conditional Mrs. Gerber lemma (mgl) as an interface

Section "The entropy curve for a binary noise layer" of `bridge.tex`. For an `N`-bit word `X`
with side information `U` available before fresh noise, `Y = X ⊕ E` with independent rate-`p`
flips, eq. (mgl) reads `𝖣(Y | U) ≤ F_{N,1}(𝖣(X | U))`, `𝖣(X | U) = N - H(X | U)`.

The curve `F_{s,t}(z) = s [1 - h(p_t * h⁻¹(1 - min{z/s, 1}))]` of eq. (function) and the proof of
(mgl) are the subject of another part of the formalization. Here they enter only through named
interface propositions, mirroring the paper's statements, for an abstract curve
`F : ℝ → ℕ → ℝ → ℝ` (`F s t z = F_{s,t}(z)`):

* `GerberBound p F`: eq. (mgl), for every finite side-information type, every finite set `W` of
  `N = |W|` sites and every joint law of `(U, X)`;
* `CurveMono F`: `F_{s,t}` is nondecreasing in `z ≥ 0`;
* `CurveSemigroup F`: eq. (semigroup), `F_{s,t}(F_{s,l}(z)) = F_{s,t+l}(z)`;
* `CurveHomog F`: homogeneity in `(s, z)`; `CurveMonoSize F`: nondecreasing in `s`;
* `CurveSaturation p F`: `F_{s,t}(z) ≤ s [1 - h(p_t)]` (the value at saturation `z = s`).

Definitions: `flipOut p φ` (the law of `(U, X ⊕ E)`), `deficit φ = |W| - H(X | U)`,
`pT p t = p_t = (1 - (1-2p)^t)/2`.

Non-vacuity (all proved here, for every `0 ≤ p ≤ 1`):
* `constCurve` (`F_{s,t}(z) = s`, i.e. `𝖣 ≤ N`) and `minCurve` (`F_{s,t}(z) = min{z, s}`, the
  paper's curve at `p = 0`, i.e. "flips do not increase the deficit") satisfy `GerberBound`,
  `CurveMono`, `CurveSemigroup`, `CurveHomog` and `CurveMonoSize`;
* `satCurve p` (`F_{s,t}(z) = s [1 - h(p_t)]`) satisfies `GerberBound`, `CurveMono`,
  `CurveHomog`, `CurveMonoSize` and `CurveSaturation` (it is the exact one-step saturation value,
  from `H(Y | U) ≥ H(Y | U, X) = N h(p)`), but not `CurveSemigroup`.
-/

noncomputable section

namespace Irrev.Bridge.Local

open Finset Real Irrev Irrev.Cap.Upper

/-! ## Words, flips and deficits -/

section Defs

variable {β W : Type*} [Fintype β] [Fintype W] [DecidableEq W]

/-- The law of `(U, Y)`, `Y = X ⊕ E` with independent rate-`p` flips, from the law of `(U, X)`. -/
def flipOut (p : ℝ) (φ : β → (W → Bool) → ℝ) : β → (W → Bool) → ℝ := pushKernel (flipLaw p) φ

/-- The conditional deficit `𝖣(X | U) = N - H(X | U)` of an `N`-bit word, `N = |W|`. -/
def deficit (φ : β → (W → Bool) → ℝ) : ℝ := Fintype.card W - condEnt φ

/-- `p_t = (1 - (1 - 2p)^t) / 2`, the flip rate of `t` steps. -/
def pT (p : ℝ) (t : ℕ) : ℝ := (1 - (1 - 2 * p) ^ t) / 2

theorem pT_one (p : ℝ) : pT p 1 = p := by unfold pT; ring

theorem logb_card_config : logb 2 (Fintype.card (W → Bool)) = Fintype.card W := by
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]

theorem deficit_nonneg {φ : β → (W → Bool) → ℝ} (hφ : IsJointLaw φ) : 0 ≤ deficit φ := by
  unfold deficit
  have := condEnt_le hφ
  rw [logb_card_config] at this
  linarith

theorem deficit_le {φ : β → (W → Bool) → ℝ} (hφ : ∀ b x, 0 ≤ φ b x) :
    deficit φ ≤ Fintype.card W := by
  unfold deficit
  linarith [condEnt_nonneg hφ]

omit [DecidableEq W] in
theorem flipLaw_comm (p : ℝ) (z y : W → Bool) : flipLaw p z y = flipLaw p y z := by
  unfold flipLaw
  exact prod_congr rfl fun v _ => by rw [Bool.xor_comm]

omit [Fintype β] in
theorem flipOut_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {φ : β → (W → Bool) → ℝ}
    (hφ : ∀ b x, 0 ≤ φ b x) (b : β) (y : W → Bool) : 0 ≤ flipOut p φ b y :=
  sum_nonneg fun x _ => mul_nonneg (hφ b x) (flipLaw_nonneg hp0 hp1 x y)

/-- Flips do not increase the deficit (the flip channel is doubly stochastic). -/
theorem deficit_flipOut_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {φ : β → (W → Bool) → ℝ}
    (hφ : ∀ b x, 0 ≤ φ b x) : deficit (flipOut p φ) ≤ deficit φ := by
  unfold deficit flipOut
  have := condEnt_le_push hφ (flipLaw p) (flipLaw_nonneg hp0 hp1) (sum_flipLaw p)
    (fun y => by simp_rw [flipLaw_comm p _ y]; exact sum_flipLaw p y)
  linarith

end Defs

/-! ## The interface -/

/-- **Eq. (mgl), the conditional Mrs. Gerber lemma**, for the curve `F` at time one: for every
finite side-information type `U`, every finite set `W` of `N = |W|` sites and every joint law of
`(U, X)`, `X ∈ {0,1}^W`, the word `Y = X ⊕ E` with fresh rate-`p` flips satisfies
`𝖣(Y | U) ≤ F_{N,1}(𝖣(X | U))`. -/
def GerberBound.{u, v} (p : ℝ) (F : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (U : Type u) [Fintype U] (W : Type v) [Fintype W] [DecidableEq W]
    (φ : U → (W → Bool) → ℝ), IsJointLaw φ →
      deficit (flipOut p φ) ≤ F (Fintype.card W) 1 (deficit φ)

/-- `F_{s,t}` is nondecreasing on `z ≥ 0` (Section "Proof and properties used below"). -/
def CurveMono (F : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ s t, 0 ≤ s → MonotoneOn (F s t) (Set.Ici 0)

/-- Eq. (semigroup): `F_{s,t}(F_{s,l}(z)) = F_{s,t+l}(z)`. -/
def CurveSemigroup (F : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ s t l z, 0 ≤ s → 0 ≤ z → 1 ≤ t → 1 ≤ l → F s t (F s l z) = F s (t + l) z

/-- Homogeneity in `(s, z)`: `F_{cs,t}(cz) = c F_{s,t}(z)` for `c > 0`. -/
def CurveHomog (F : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ c s t z, 0 < c → 0 ≤ s → 0 ≤ z → F (c * s) t (c * z) = c * F s t z

/-- `F_{s,t}(z)` is nondecreasing in `s ≥ 0`. -/
def CurveMonoSize (F : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ t z s s', 0 ≤ s → s ≤ s' → 0 ≤ z → F s t z ≤ F s' t z

/-- The saturation value: `F_{s,t}(z) ≤ F_{s,t}(s) = s [1 - h(p_t)]`. -/
def CurveSaturation (p : ℝ) (F : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ s t z, 0 ≤ s → 0 ≤ z → 1 ≤ t → F s t z ≤ s * (1 - binEntBits (pT p t))

/-- Iterating the one-step curve gives `F_{s,T}` (eq. (semigroup)). -/
theorem CurveSemigroup.iterate {F : ℝ → ℕ → ℝ → ℝ} (hF : CurveSemigroup F) {s : ℝ}
    (hs : 0 ≤ s) {z : ℝ} (hz : 0 ≤ z) {T : ℕ} (hT : 1 ≤ T) : (F s 1)^[T] z = F s T z := by
  induction T with
  | zero => omega
  | succ T ih =>
    rcases Nat.eq_zero_or_pos T with rfl | hT'
    · rfl
    · rw [Function.iterate_succ_apply', ih hT', hF s 1 T z hs hz le_rfl hT', add_comm]

/-! ## Non-vacuity -/

/-- `F_{s,t}(z) = s`: the trivial bound `𝖣 ≤ N`. -/
def constCurve : ℝ → ℕ → ℝ → ℝ := fun s _ _ => s

/-- `F_{s,t}(z) = min{z, s}`: the curve (function) at `p = 0`. -/
def minCurve : ℝ → ℕ → ℝ → ℝ := fun s _ z => min z s

/-- `F_{s,t}(z) = s [1 - h(p_t)]`: the saturation value. -/
def satCurve (p : ℝ) : ℝ → ℕ → ℝ → ℝ := fun s t _ => s * (1 - binEntBits (pT p t))

theorem gerberBound_constCurve {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    GerberBound p constCurve := by
  intro U _ W _ _ φ hφ
  exact deficit_le (flipOut_nonneg hp0 hp1 hφ.nonneg)

theorem gerberBound_minCurve {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : GerberBound p minCurve := by
  intro U _ W _ _ φ hφ
  exact le_min (deficit_flipOut_le hp0 hp1 hφ.nonneg)
    (deficit_le (flipOut_nonneg hp0 hp1 hφ.nonneg))

theorem curveMono_constCurve : CurveMono constCurve := fun _ _ _ _ _ _ _ _ => le_rfl

theorem curveMono_minCurve : CurveMono minCurve :=
  fun _ _ _ _ _ _ _ h => min_le_min_right _ h

theorem curveSemigroup_constCurve : CurveSemigroup constCurve := fun _ _ _ _ _ _ _ _ => rfl

theorem curveSemigroup_minCurve : CurveSemigroup minCurve := by
  intro s t l z _ _ _ _
  simp [minCurve]

theorem curveHomog_constCurve : CurveHomog constCurve := fun _ _ _ _ _ _ _ => rfl

theorem curveHomog_minCurve : CurveHomog minCurve := by
  intro c s t z hc _ _
  simp only [minCurve]
  exact (mul_min_of_nonneg _ _ hc.le).symm

theorem curveMonoSize_constCurve : CurveMonoSize constCurve := fun _ _ _ _ _ h _ => h

theorem curveMonoSize_minCurve : CurveMonoSize minCurve :=
  fun _ _ _ _ _ h _ => min_le_min_left _ h

theorem curveMono_satCurve (p : ℝ) : CurveMono (satCurve p) := fun _ _ _ _ _ _ _ _ => le_rfl

theorem curveHomog_satCurve (p : ℝ) : CurveHomog (satCurve p) := by
  intro c s t z _ _ _
  simp only [satCurve]; ring

theorem curveMonoSize_satCurve (p : ℝ) : CurveMonoSize (satCurve p) := by
  intro t z s s' _ h _
  simp only [satCurve]
  exact mul_le_mul_of_nonneg_right h (sub_nonneg.2 (binEntBits_le_one _))

theorem curveSaturation_satCurve (p : ℝ) : CurveSaturation p (satCurve p) :=
  fun _ _ _ _ _ _ => le_rfl

/-! ## The entropy of the flips -/

section FlipEntropy

variable {β W : Type*} [Fintype β] [Fintype W] [DecidableEq W]

theorem sum_flipLaw_mul_log (p : ℝ) (x : W → Bool) (v : W) :
    ∑ y, flipLaw p x y * log (flipProb p (xor (x v) (y v))) =
      p * log p + (1 - p) * log (1 - p) := by
  set g : W → Bool → ℝ := fun u b =>
    flipProb p (xor (x u) b) * (if u = v then log (flipProb p (xor (x u) b)) else 1)
  have hpt : ∀ y : W → Bool,
      flipLaw p x y * log (flipProb p (xor (x v) (y v))) = ∏ u, g u (y u) := by
    intro y
    simp only [g, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    rfl
  rw [sum_congr rfl fun y _ => hpt y, sum_prod_sites, prod_eq_single v]
  · simp only [g, ite_true]
    cases x v
    · simp [flipProb]
    · simp [flipProb]; ring
  · intro u _ hu
    simp only [g, hu, ite_false, mul_one]
    exact flipProb_add p (x u)
  · simp

/-- The product flip law carries `N h(p)` nats. -/
theorem sum_negMulLog_flipLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : W → Bool) :
    ∑ y, negMulLog (flipLaw p x y) = Fintype.card W * Real.binEntropy p := by
  have hpt : ∀ y, negMulLog (flipLaw p x y) =
      -∑ v, flipLaw p x y * log (flipProb p (xor (x v) (y v))) := by
    intro y
    rcases (flipLaw_nonneg hp0 hp1 x y).eq_or_lt with h | h
    · rw [← h]; simp
    · have hne : ∀ v ∈ (univ : Finset W), flipProb p (xor (x v) (y v)) ≠ 0 :=
        prod_ne_zero_iff.1 h.ne'
      rw [negMulLog, ← mul_sum, ← Real.log_prod hne]
      unfold flipLaw
      ring
  rw [sum_congr rfl fun y _ => hpt y, sum_neg_distrib, sum_comm]
  simp only [sum_flipLaw_mul_log, sum_const, card_univ, nsmul_eq_mul]
  unfold Real.binEntropy
  rw [log_inv, log_inv]
  ring

/-- `H(Y | U) ≥ H(Y | U, X) = N h(p)`. -/
theorem card_mul_binEntBits_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {φ : β → (W → Bool) → ℝ}
    (hφ : IsJointLaw φ) : Fintype.card W * binEntBits p ≤ condEnt (flipOut p φ) := by
  classical
  set ψ : β × (W → Bool) → (W → Bool) → ℝ := fun q y => φ q.1 q.2 * flipLaw p q.2 y
  have hψ : ∀ q y, 0 ≤ ψ q y := fun q y => mul_nonneg (hφ.nonneg _ _) (flipLaw_nonneg hp0 hp1 _ _)
  have hg := condEnt_le_garble hψ (fun q b => if q.1 = b then (1 : ℝ) else 0)
    (fun q b => by split_ifs <;> norm_num) (fun q => by simp)
  have hout : (fun b y => ∑ q : β × (W → Bool), (if q.1 = b then (1 : ℝ) else 0) * ψ q y) =
      flipOut p φ := by
    funext b y
    simp only [ψ, flipOut, pushKernel, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type]
    rw [sum_eq_single b]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  rw [hout] at hg
  refine le_trans (le_of_eq ?_) hg
  have hent : ∀ x : W → Bool, gEnt (flipLaw p x) = Fintype.card W * Real.binEntropy p := by
    intro x
    unfold gEnt
    rw [sum_flipLaw, negMulLog_one, sub_zero, sum_negMulLog_flipLaw hp0 hp1]
  unfold condEnt binEntBits
  have e : ∀ q : β × (W → Bool), gEnt (ψ q) = φ q.1 q.2 * (Fintype.card W * Real.binEntropy p) :=
    fun q => by rw [show ψ q = fun y => φ q.1 q.2 * flipLaw p q.2 y from rfl, gEnt_mul, hent]
  rw [sum_congr rfl fun q _ => e q, ← sum_mul, Fintype.sum_prod_type, hφ.sum_eq_one, one_mul,
    mul_div_assoc]

theorem gerberBound_satCurve {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    GerberBound p (satCurve p) := by
  intro U _ W _ _ φ hφ
  unfold deficit satCurve
  rw [pT_one]
  have := card_mul_binEntBits_le hp0 hp1 hφ
  linarith

end FlipEntropy

end Irrev.Bridge.Local
