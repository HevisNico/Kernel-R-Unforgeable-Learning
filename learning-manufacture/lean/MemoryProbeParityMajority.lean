import MemoryProbeParity
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Amplification of the odd-cycle sign

Theorem 4, p. 16 of *When can one network certify a memory law for all networks?*
The sample space consists of all M × l noise bits. The proof factors a finite sum
twice. For a cycle with bias b = η^l the exponential moment at −log(1+b) is
1 − b²/2. This gives the stated error bound even when a tie is counted as an error.
-/

noncomputable section

namespace MemoryProbe.Parity

open Finset Filter Real
open scoped Topology

variable {l M : ℕ}

private theorem sum_iid {α : Type} [Fintype α] (n : ℕ) (f : α → ℝ) :
    (∑ z : Fin n → α, ∏ i, f (z i)) = (∑ a, f a) ^ n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) ↦ f a)]
  simp

/-- Law of the edge noises on a single cycle. -/
def cycleLaw (η : ℝ) (z : Fin l → Bool) : ℝ := ∏ i, noise η (z i)

theorem cycle_sum (η : ℝ) (l : ℕ) : ∑ z : Fin l → Bool, cycleLaw η z = 1 := by
  unfold cycleLaw
  rw [sum_iid, noise_sum, one_pow]

theorem cycle_bias (η : ℝ) (l : ℕ) :
    (∑ z : Fin l → Bool, cycleLaw η z * parity z) = η ^ l := by
  simp only [cycleLaw, parity, ← prod_mul_distrib]
  rw [sum_iid l (fun a ↦ noise η a * sgn a), noise_mean]

theorem parity_sign (z : Fin l → Bool) : parity z = 1 ∨ parity z = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq, parity, ← prod_mul_distrib]
  simp [sgn_mul_self]

private theorem tilt_affine {b : ℝ} (hb : 0 ≤ b) (z : Fin l → Bool) :
    exp (-log (1 + b) * parity z) =
      ((1 + b)⁻¹ + (1 + b)) / 2 + ((1 + b)⁻¹ - (1 + b)) / 2 * parity z := by
  have hp : 0 < 1 + b := by positivity
  rcases parity_sign z with h | h
  · rw [h, mul_one, exp_neg, exp_log hp]
    ring
  · rw [h, mul_neg_one, neg_neg, exp_log hp]
    ring

theorem cycle_moment {η : ℝ} (h₀ : 0 ≤ η) (l : ℕ) :
    (∑ z : Fin l → Bool, cycleLaw η z * exp (-log (1 + η ^ l) * parity z)) =
      1 - (η ^ l) ^ 2 / 2 := by
  have h : 0 < 1 + η ^ l := by positivity
  simp_rw [tilt_affine (pow_nonneg h₀ l), mul_add, mul_left_comm (cycleLaw η _) _ (parity _)]
  rw [sum_add_distrib, ← sum_mul, cycle_sum, ← mul_sum, cycle_bias]
  field_simp
  ring

/-- All independent edge noises on M disjoint cycles of length l. -/
def chainLaw (η : ℝ) (z : Fin M → Fin l → Bool) : ℝ := ∏ i, cycleLaw η (z i)

theorem chain_sum (η : ℝ) (l M : ℕ) :
    ∑ z : Fin M → Fin l → Bool, chainLaw η z = 1 := by
  unfold chainLaw
  rw [sum_iid, cycle_sum, one_pow]

theorem chain_nonneg {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (z : Fin M → Fin l → Bool) :
    0 ≤ chainLaw η z :=
  prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ noise_nonneg h₀ h₁ _

theorem chain_moment {η : ℝ} (h₀ : 0 ≤ η) (l M : ℕ) :
    (∑ z : Fin M → Fin l → Bool,
      chainLaw η z * exp (-log (1 + η ^ l) * ∑ i, parity (z i))) =
      (1 - (η ^ l) ^ 2 / 2) ^ M := by
  simp only [chainLaw, mul_sum, exp_sum, ← prod_mul_distrib]
  rw [sum_iid M (fun a ↦ cycleLaw η a * exp (-log (1 + η ^ l) * parity a)),
    cycle_moment h₀]

/-- Majority of observed cycle products. A tied vote chooses the positive sign. -/
def majority (a : Fin M → ℝ) : Bool := decide ((∑ i, a i) < 0)

/-- Vote on an arbitrary oriented collection of odd cycles, after transport from
a common root. The expression on the right is independent of every private bit. -/
theorem majority_eq {l M : ℕ} (hl : Odd l) (σ : Fin M → Equiv.Perm (Fin l))
    (x : Fin M → Fin l → State) (root : Bool) (rev z : Fin M → Fin l → Bool) :
    majority (fun j ↦ ∏ i, aligned (x j i) (x j (σ j i)) root (rev j i) (z j i)) =
      majority (fun j ↦ sgn root * parity (z j)) := by
  simp_rw [odd_cycle hl]

private theorem wrong_vote (root : Bool) (z : Fin M → Fin l → Bool)
    (h : majority (fun j ↦ sgn root * parity (z j)) ≠ root) :
    (∑ j, parity (z j)) ≤ 0 := by
  cases root <;> simp [majority, sgn, sum_neg_distrib] at h <;> linarith

/-- Error probability conditional on the root bit. -/
def error (η : ℝ) (l M : ℕ) (root : Bool) : ℝ :=
  ∑ z : Fin M → Fin l → Bool,
    if majority (fun j ↦ sgn root * parity (z j)) ≠ root then chainLaw η z else 0

theorem error_nonneg {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (l M : ℕ) (root : Bool) :
    0 ≤ error η l M root := by
  apply sum_nonneg
  intro z _
  exact ite_nonneg (chain_nonneg h₀ h₁ z) le_rfl

theorem error_le_geometric {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (l M : ℕ) (root : Bool) :
    error η l M root ≤ (1 - (η ^ l) ^ 2 / 2) ^ M := by
  rw [← chain_moment h₀]
  apply sum_le_sum
  intro z _
  have hn := chain_nonneg h₀ h₁ z
  split
  · rename_i h
    apply le_mul_of_one_le_right hn
    apply one_le_exp_iff.mpr
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr
      (log_nonneg (le_add_of_nonneg_right (pow_nonneg h₀ _)))) (wrong_vote root z h)
  · exact mul_nonneg hn (exp_pos _).le

/-- The exponential bound on p. 16, valid for either root and also for even M. -/
theorem majority_bound {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (l M : ℕ) (root : Bool) :
    error η l M root ≤ exp (-(M : ℝ) * η ^ (2 * l) / 2) := by
  refine (error_le_geometric h₀ h₁ l M root).trans ?_
  rw [mul_comm 2 l, pow_mul, show -(M : ℝ) * (η ^ l) ^ 2 / 2 =
    M * (-((η ^ l) ^ 2) / 2) by ring, exp_nat_mul]
  have hb : (η ^ l) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg h₀ _) (pow_le_one₀ h₀ h₁)
  apply pow_le_pow_left₀ (by linarith)
  linarith [add_one_le_exp (-((η ^ l) ^ 2) / 2)]

theorem error_tendsto_zero {η : ℝ} (h₀ : 0 < η) (h₁ : η ≤ 1) (l : ℕ) (root : Bool) :
    Tendsto (fun M ↦ error η l M root) atTop (𝓝 0) := by
  have hb : (η ^ l) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg h₀.le _) (pow_le_one₀ h₀.le h₁)
  have hc : 0 < (η ^ l) ^ 2 := by positivity
  have ht : Tendsto (fun M : ℕ ↦ (1 - (η ^ l) ^ 2 / 2) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun M ↦ error_nonneg h₀.le h₁ l M root) (fun M ↦ error_le_geometric h₀.le h₁ l M root)

/-- Average over the two equally likely root signs. This calibration also handles a
deterministic tie rule when M is even. -/
def meanError (η : ℝ) (l M : ℕ) : ℝ :=
  (error η l M false + error η l M true) / 2

/-- Each of the two states with the predicted first bit is assigned mass (1-p)/2.
The other two receive p/2 each. Against the uniform prior this gives the two
likelihood ratios 2(1-p) and 2p. -/
def score (p : ℝ) : ℝ :=
  ((1 - p) * log (2 * (1 - p)) + p * log (2 * p)) / log 2

private theorem score_term (q : ℝ) : q * log (2 * q) = q * log 2 + q * log q := by
  by_cases h : q = 0
  · simp [h]
  · rw [log_mul (by norm_num) h, mul_add]

theorem score_eq (p : ℝ) : score p = 1 - binEntropy p / log 2 := by
  have h : 0 < log 2 := log_pos one_lt_two
  rw [score, score_term, score_term, binEntropy, log_inv, log_inv]
  field_simp
  ring

/-- One-bit limit of the calibrated honest predictor for the odd-cycle statistic.
For even cycles the root factor is absent by `even_cycle`. -/
theorem gain_tendsto_one {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) (l : ℕ) :
    Tendsto (fun M ↦ score (meanError η l M)) atTop (𝓝 1) := by
  have he : Tendsto (meanError η l) atTop (𝓝 0) := by
    unfold meanError
    simpa using ((error_tendsto_zero h₀ h₁.le l false).add
      (error_tendsto_zero h₀ h₁.le l true)).div_const (2 : ℝ)
  have hh := binEntropy_continuous.continuousAt.tendsto.comp he
  simp_rw [score_eq]
  simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hh.div_const (log 2))

/-- Taking the supremum over finite chain lengths already reaches one bit. -/
theorem honest_gain_lub {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) (l : ℕ) :
    IsLUB (Set.range fun M : ℕ ↦ score (meanError η l (M + 1))) 1 := by
  constructor
  · rintro _ ⟨M, rfl⟩
    change score (meanError η l (M + 1)) ≤ 1
    rw [score_eq]
    have hm (r : Bool) : error η l (M + 1) r ≤ 1 := by
      refine (majority_bound h₀.le h₁.le _ _ r).trans ?_
      apply exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
        (by positivity)
    have hpos : 0 ≤ meanError η l (M + 1) := div_nonneg
      (add_nonneg (error_nonneg h₀.le h₁.le _ _ _) (error_nonneg h₀.le h₁.le _ _ _))
      (by positivity)
    have hle : meanError η l (M + 1) ≤ 1 := by
      unfold meanError
      linarith [hm true, hm false]
    exact sub_le_self _ (div_nonneg (binEntropy_nonneg hpos hle) (log_pos one_lt_two).le)
  · intro b hb
    apply le_of_tendsto (gain_tendsto_one h₀ h₁ l)
    filter_upwards [eventually_ge_atTop 1] with M hM
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [Nat.add_comm]
    exact hb ⟨k, rfl⟩

end MemoryProbe.Parity
