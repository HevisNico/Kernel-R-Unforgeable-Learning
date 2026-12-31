import MemoryProbeSampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A finite-sample lower bound from a one-movie divergence

*When can one network certify a memory law for all networks?*, Theorem 6, page 23.

The two simple hypotheses may have zero cells. Absolute continuity is explicit.
The product formula and the testing bound apply to arbitrary randomized tests.
The bound on the one-movie divergence is a separate model-specific input.
-/

noncomputable section

namespace MemoryProbe.Sampling

open Finset Real

variable {Ω : Type} [Fintype Ω] {P Q : Ω → ℝ} {N : ℕ}

/-- On a finite alphabet, the alternative puts no mass on null cells of `P`. -/
def Dominated (Q P : Ω → ℝ) : Prop := ∀ y, P y = 0 → Q y = 0

def chiSquare (Q P : Ω → ℝ) : ℝ := ∑ y, (Q y - P y)^2 / P y

def variation (Q P : Ω → ℝ) : ℝ := (∑ y, |Q y - P y|) / 2

omit [Fintype Ω] in
theorem Dominated.iid (h : Dominated Q P) (N : ℕ) :
    Dominated (iid (N := N) Q) (iid P) := by
  intro x hx
  obtain ⟨i, hi, hz⟩ := prod_eq_zero_iff.mp hx
  exact prod_eq_zero hi (h _ hz)

theorem chiSquare_nonneg (hP : Law P) (Q : Ω → ℝ) : 0 ≤ chiSquare Q P :=
  sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hP.nonneg y)

theorem chiSquare_shift (hP : Law P) (hQ : Law Q) (h : Dominated Q P) :
    1 + chiSquare Q P = ∑ y, Q y ^ 2 / P y := by
  have term (y : Ω) : (Q y - P y)^2 / P y = Q y ^ 2 / P y - 2 * Q y + P y := by
    by_cases hz : P y = 0
    · simp [h y hz, hz]
    field_simp
    ring
  simp only [chiSquare, term, sum_add_distrib, sum_sub_distrib, ← mul_sum, hP.total, hQ.total]
  ring

/-- The shifted divergence multiplies across independent movies. -/
theorem chiSquare_iid (hP : Law P) (hQ : Law Q) (h : Dominated Q P) (N : ℕ) :
    1 + chiSquare (iid (N := N) Q) (iid P) = (1 + chiSquare Q P)^N := by
  rw [chiSquare_shift (hP.iid N) (hQ.iid N) (h.iid N), chiSquare_shift hP hQ h]
  calc
    _ = ∑ x : Fin N → Ω, ∏ i, Q (x i)^2 / P (x i) := by
      simp only [iid, prod_div_distrib, prod_pow]
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin N) (y : Ω) => Q y^2 / P y)]
      simp

theorem variation_sq_le (hP : Law P) (h : Dominated Q P) :
    (2 * variation Q P)^2 ≤ chiSquare Q P := by
  rw [variation, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hs : (∑ y, |Q y - P y|)^2 ≤ (∑ y, P y) * chiSquare Q P := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => hP.nonneg i)
      (fun i _ => div_nonneg (sq_nonneg _) (hP.nonneg i)) ?_
    intro i _
    by_cases hi : P i = 0
    · simp [hi, h i hi]
    rw [sq_abs, mul_div_cancel₀ _ hi]
  rwa [hP.total, one_mul] at hs


/-- The probability of rejection at observation `x` may be any number in
`[0,1]`, including a deterministic choice. -/
def ErrorsAtMost (P Q : Ω → ℝ) (reject : Ω → ℝ) (α : ℝ) : Prop :=
  (∀ x, 0 ≤ reject x ∧ reject x ≤ 1) ∧
  (∑ x, P x * reject x) ≤ α ∧ (∑ x, Q x * (1 - reject x)) ≤ α

theorem testing_gap {reject : Ω → ℝ} {α : ℝ} (hP : Law P) (hQ : Law Q)
    (test : ErrorsAtMost P Q reject α) : 1 - 2 * α ≤ variation Q P := by
  obtain ⟨prob, first, second⟩ := test
  have term (y : Ω) : 2 * (Q y * reject y - P y * reject y) - (Q y - P y) ≤ |Q y - P y| := by
    rcases le_total (P y) (Q y) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (prob y).2)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [mul_nonneg (sub_nonneg.mpr h) (prob y).1]
  have hs := sum_le_sum (s := univ) (fun y _ => term y)
  simp only [sum_sub_distrib, ← mul_sum, hP.total, hQ.total] at hs
  simp only [mul_sub, mul_one, sum_sub_distrib, hQ.total] at second
  unfold variation
  linarith

/-- Page 23, product total-variation bound with an arbitrary single-movie
divergence bound `d`. The paper substitutes `d = 2^(3*m) * η^4`. -/
theorem variation_iid_le (hP : Law P) (hQ : Law Q) (h : Dominated Q P)
    {d : ℝ} (hd : chiSquare Q P ≤ d) (N : ℕ) :
    variation (iid (N := N) Q) (iid P) ≤ √((1 + d)^N - 1) / 2 := by
  have hu := variation_sq_le (hP.iid N) (h.iid N)
  have he := chiSquare_iid hP hQ h N
  have hpow : (1 + chiSquare Q P)^N ≤ (1 + d)^N :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (chiSquare_nonneg hP Q))
      (add_le_add_right hd 1) _
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- A necessary number of samples for any test with both errors at most `α`.
Taking logarithms keeps an explicit positive constant at each fixed `α < 1/2`. -/
theorem samples_necessary (hP : Law P) (hQ : Law Q) (h : Dominated Q P)
    {d α : ℝ} (hd : chiSquare Q P ≤ d) (ha : α < 1 / 2)
    {reject : (Fin N → Ω) → ℝ} (test : ErrorsAtMost (iid P) (iid Q) reject α) :
    log (1 + 4 * (1 - 2 * α)^2) ≤ N * d := by
  have hd0 := (chiSquare_nonneg hP Q).trans hd
  have htv := (testing_gap (hP.iid N) (hQ.iid N) test).trans
    (variation_iid_le hP hQ h hd N)
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 2 * α) htv 2
  have hd1 : (1 + d)^N - 1 ≥ 0 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  rw [div_pow, sq_sqrt hd1] at hs
  have hprod : 1 + 4 * (1 - 2 * α)^2 ≤ (1 + d)^N := by linarith
  calc
    _ ≤ log ((1 + d)^N) := Real.log_le_log (by positivity) hprod
    _ = N * log (1 + d) := Real.log_pow _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + d)]) (Nat.cast_nonneg _)

/-- The inverse-square statistical lower bound, conditional on a separated
alternative having one-movie divergence at most `C * γ²`. -/
theorem inverse_square_necessary (hP : Law P) (hQ : Law Q) (h : Dominated Q P)
    {C γ α : ℝ} (hd : chiSquare Q P ≤ C * γ^2) (ha : α < 1 / 2)
    (hC : 0 < C) (hg : 0 < γ) {reject : (Fin N → Ω) → ℝ}
    (test : ErrorsAtMost (iid P) (iid Q) reject α) :
    0 < log (1 + 4 * (1 - 2 * α)^2) / C ∧
      log (1 + 4 * (1 - 2 * α)^2) / C / γ^2 ≤ N := by
  refine ⟨div_pos (Real.log_pos ?_) hC, ?_⟩
  · have hp : 0 < 1 - 2 * α := by linarith
    exact lt_add_of_pos_right _ (by positivity)
  · rw [div_div, div_le_iff₀ (by positivity)]
    exact samples_necessary hP hQ h hd ha test

end MemoryProbe.Sampling
