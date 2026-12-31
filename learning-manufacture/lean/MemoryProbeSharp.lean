import MemoryProbeDeficit
import MemoryProbeParity
import Mathlib.Tactic.NormNum

/-!
# Sharpness of the square-root rate

Page 23 of *When can one network certify a memory law for all networks?*.
For the four-state sensor (9) the weighted distance to every model (1)
is at least η/16, while the probe deficit is at most b η² / ln 2.
The lower bound allows the competing model to change the prior.
-/

noncomputable section

namespace MemoryProbe.Parity

open Finset
open Real (log logb)

def fair (_ : State) : ℝ := 1 / 4

def ratio (η : ℝ) (x y a : State) : ℝ := 4 * channel η x y a

theorem ratio_balanced {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η < 1) :
    Balanced fair fair (ratio η) := by
  have undo (x y a : State) : fair a * ratio η x y a = channel η x y a := by
    unfold fair ratio
    ring
  refine ⟨fun _ => by norm_num [fair], by norm_num [fair, State, Fintype.card_prod],
    fun _ => by norm_num [fair], by norm_num [fair, State, Fintype.card_prod], ?_, ?_, ?_, ?_⟩
  · intro x y a
    unfold ratio channel
    split
    · exact mul_nonneg (by norm_num) (noise_nonneg h₀ h₁.le _)
    simp
  · intro a b
    simp only [undo, channel_sum]
  · intro a y
    have := (balanced η a y).1
    simp only [fair, ratio, ← mul_assoc, ← mul_sum]
    linarith
  intro b y
  have := (balanced η b y).2
  simp only [fair, ratio, ← mul_assoc, ← mul_sum]
  linarith

theorem ratio_scale (η : ℝ) : scale fair fair (ratio η) = 2 * (1 + η ^ 2) := by
  have term (a b y) : fair y * ratio η a b y ^ 2 = channel η a b y ^ 2 / (1 / 4) := by
    unfold fair ratio
    ring
  unfold scale
  simp_rw [term]
  simp only [fair, ← mul_sum]
  linarith [kappa η]

theorem ratio_support {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η < 1) (x y a : State) :
    0 < ratio η x y a ↔ a.1 = (x.1 ^^ y.1) := by
  rw [ratio, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 4), channel_pos_iff h₀ h₁]

variable {V : Type} [Fintype V] [DecidableEq V] {E : Finset (V × V)}

/-- In the reference model, all tree parities fix every chord parity. -/
theorem clean_saturated (E : Finset (V × V)) : Saturated E (ratio 0) 2 := by
  intro t ht w x hx y hy e he _
  let diff := fun i => (x i).1 ^^ (y i).1
  have move (a b) (hab : (a,b) ∈ t) : diff a = diff b := by
    have h := ((ratio_support le_rfl zero_lt_one _ _ _).mp
      (hx (a,b) (ht.subset hab))).symm.trans
      ((ratio_support le_rfl zero_lt_one _ _ _).mp (hy (a,b) hab))
    exact (show ∀ u v s r : Bool, (u ^^ v) = (s ^^ r) → (u ^^ s) = (v ^^ r) by decide)
      _ _ _ _ h
  have eq := (ht.propagate (fun i => diff e.1 = diff i)
    (fun a b hab => by rw [move a b hab]) e.1 (mem_univ _) e.2 (mem_univ _)).mp rfl
  have hp := (ratio_support le_rfl zero_lt_one _ _ _).mp (hx e he)
  have parity : (w e).1 = ((y e.1).1 ^^ (y e.2).1) := hp.trans
    ((show ∀ u v s r : Bool, (u ^^ s) = (v ^^ r) → (u ^^ v) = (s ^^ r) by decide) _ _ _ _ eq)
  norm_num [ratio, channel_zero, parity]

def deficit (E : Finset (V × V)) (η : ℝ) : ℝ :=
  rank E * logb 2 (scale fair fair (ratio η)) - tcBits E fair fair (ratio η)

/-- The upper half of the two-sided deficit estimate on page 23. -/
theorem quadratic_deficit [Nonempty V] (conn : Connected fun i j => (i,j) ∈ E)
    {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η < 1) :
    deficit E η ≤ rank E * logb 2 (1 + η ^ 2) ∧
      rank E * logb 2 (1 + η ^ 2) ≤ rank E * η ^ 2 / log 2 := by
  have low := tcBits_lower (ratio_balanced h₀ h₁) (ratio_balanced le_rfl zero_lt_one)
    conn (by norm_num : (0 : ℝ) < 2) (clean_saturated E)
    (fun a b y h => (ratio_support le_rfl zero_lt_one a b y).mpr ((ratio_support h₀ h₁ a b y).mp h))
  have pos : 0 < 1 + η^2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  constructor
  · rw [deficit, ratio_scale, Real.logb_mul (by norm_num) pos.ne', mul_add]
    linarith
  rw [Real.logb, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [Real.log_le_sub_one_of_pos pos]

def tv (p q : State → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

def meanTV (W Z : State → State → State → ℝ) : ℝ :=
  (∑ x, ∑ y, tv (W x y) (Z x y)) / 16

private theorem triangle (p q r : State → ℝ) : tv p q ≤ tv p r + tv q r := by
  rw [tv, tv, tv, ← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  simpa only [abs_sub_comm (r i) (q i)] using abs_sub_le (p i) (r i) (q i)

/-- The two diagonal rows are exactly η apart. -/
theorem diagonal_tv {η : ℝ} (h₀ : 0 ≤ η) :
    tv (channel η (false,false) (false,false)) (channel η (true,false) (true,false)) = η := by
  have e : (1 + η) / 2 - (1 + -η) / 2 = η := by ring
  have e' : (1 + -η) / 2 - (1 + η) / 2 = -η := by ring
  simp [tv, Fintype.sum_prod_type, channel, noise, sgn, e, e', abs_of_nonneg h₀]

/-- Each row of the sensor is η/2 from the corresponding clean row. -/
theorem perturbation {η : ℝ} (h₀ : 0 ≤ η) (x y : State) :
    tv (channel η x y) (channel 0 x y) = η / 2 := by
  simp only [tv, Fintype.sum_prod_type, Fintype.sum_bool, channel]
  generalize (x.1 ^^ x.2 ^^ y.2) = s
  generalize (x.1 ^^ y.1) = t
  cases s <;> cases t <;>
    simp [noise, sgn] <;> ring_nf <;> norm_num [abs_mul, abs_of_nonneg h₀] <;> ring

/-- The competing prior is arbitrary. Only the common diagonal of a
difference channel is used. -/
theorem separation {η : ℝ} (h₀ : 0 ≤ η) {p : State → ℝ} {W : State → State → State → ℝ}
    (model : DifferenceModel p W) : η / 16 ≤ meanTV (channel η) W := by
  let a : State := (false,false)
  let b : State := (true,false)
  let d := fun x y => tv (channel η x y) (W x y)
  have nn (x y) : 0 ≤ d x y := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have row (x) : d x x ≤ ∑ y, d x y := single_le_sum (fun y _ => nn x y) (mem_univ x)
  have common : W a a = W b b := by
    obtain ⟨H, _, _, f, ν, _, _, _, _, h⟩ := model
    funext l
    simp only [h, mul_inv_cancel]
  have diag : η ≤ d a a + d b b := by
    have h := triangle (channel η a a) (channel η b b) (W a a)
    rw [diagonal_tv h₀] at h
    simpa only [d, common] using h
  have two : (∑ y, d a y) + (∑ y, d b y) ≤ ∑ x, ∑ y, d x y := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun x => ∑ y, d x y)
      (subset_univ ({a,b} : Finset State)) (fun x _ _ => sum_nonneg fun y _ => nn x y)
    rwa [sum_pair (by decide : a ≠ b)] at h
  exact div_le_div_of_nonneg_right (diag.trans ((add_le_add (row a) (row b)).trans two))
    (by norm_num)

/-- The gap is strictly positive on every probe in the chromatic theorem.
The same example thus has a genuine deficit and a linear distance obstruction. -/
theorem sharpness [Nonempty V] (asym : ∀ i j, (i,j) ∈ E → (j,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E)
    (hχ : ¬ ∃ c : V → Fin 3, ∀ i j, (i,j) ∈ E → c i ≠ c j)
    {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) :
    0 < deficit E η ∧ deficit E η ≤ rank E * η ^ 2 / log 2 ∧
      ∀ p W, DifferenceModel p W → η / 16 ≤ meanTV (channel η) W := by
  have B := ratio_balanced h₀.le h₁
  have upper := quadratic_deficit conn h₀.le h₁
  refine ⟨sub_pos.mpr ((tcBits_le B (fun i h => asym i i h h) conn).lt_of_ne ?_),
    upper.1.trans upper.2, fun _ _ h => separation h₀.le h⟩
  intro he
  have hm := (theorem1_likelihood B asym conn hχ).mp he
  have undo (a b y) : fair y * ratio η a b y = channel η a b y := by
    unfold fair ratio
    ring
  simp only [undo] at hm
  have h := separation h₀.le hm
  simp [meanTV, tv] at h
  linarith

end MemoryProbe.Parity
