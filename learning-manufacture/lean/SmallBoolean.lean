module

public import SmallTime

/-! Average absolute correlation over the uniform coefficient words and the private tape. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

variable {k l N c S T a : ℕ} {Q Ω : Type} [Fintype Q]

def correlation (P : Strategy N c Q) (T : ℕ) (s : Words N c) :=
  ‖𝔼 x, character (P.answer T s x) * character (evaluate N c x s)‖

theorem averaged (P : Strategy N c Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (u : Regime k l (data N c) a S) (den : denominator (3*c) ≤ k)
    (hw : Fintype.card Q ≤ 2^S) (cap : T ≤ k*data N c) :
    (𝔼 s, correlation P T s) ≤ ((2:ℝ)^a)⁻¹ := by
  let good (s : Words N c) := Strong (array N c s) (16*depth k l*panel k l (data N c))
  have aux (s : Words N c) : correlation P T s ≤ ((2:ℝ)^(a+1))⁻¹ +
      if ¬good s then (1:ℝ) else 0 := by
    by_cases h : good s
    · simp only [h,not_true_eq_false,ite_false,add_zero,correlation,Strategy.answer,
        evaluate,ite_eq_left en,output_eq]
      exact fixed character nontrivial (P.machine s) (fun q => character (P.label s q))
        (fun _ => (character.norm_apply _).le) u h hw cap
    rw [ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    unfold correlation
    refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty fun x _ => ?_)
    rw [norm_mul,character.norm_apply,character.norm_apply,one_mul]
  have v := Finset.expect_le_expect (s := Finset.univ) fun s _ => aux s
  rw [Finset.expect_add_distrib,Fintype.expect_const] at v
  have ex := exceptional hc u den
  rw [Sampling.indicator] at ex
  have bad : (𝔼 s, if ¬good s then (1:ℝ) else 0) ≤ ((2:ℝ)^(a+1))⁻¹ := by
    refine le_trans ?_ ex
    refine Finset.expect_le_expect fun s _ => ?_
    unfold good
    by_cases h : Strong (array N c s) (16*depth k l*panel k l (data N c)) <;> simp [h]
  refine v.trans ((add_le_add_right bad _).trans_eq ?_)
  rw [pow_succ,mul_inv_rev]
  ring

variable [Fintype Ω]

theorem randomized (μ : Law Ω) (P : Ω → Strategy N c Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (u : Regime k l (data N c) a S) (den : denominator (3*c) ≤ k)
    (hw : Fintype.card Q ≤ 2^S) (cap : T ≤ k*data N c) :
    ∑ w, μ.weight w * (𝔼 s, correlation (P w) T s) ≤ ((2:ℝ)^a)⁻¹ := by
  have v := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_left (averaged (P w) hc en u den hw cap) (μ.pos w)
  rwa [← Finset.sum_mul,μ.total,one_mul] at v

omit [Fintype Q] in
theorem absolute (μ : Law Ω) (P : Ω → Strategy N c Q) (T : ℕ) :
    |2 * success μ P T - 1| ≤ ∑ w, μ.weight w * (𝔼 s, correlation (P w) T s) := by
  have eq (w : Ω) (s : Words N c) : |2*(P w).hit T s-1| = correlation (P w) T s := by
    unfold correlation
    simp_rw [sign]
    rw [Finset.expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect,← cast_avg]
    have e : (↑(2 * (P w).hit T s - 1) : ℂ) = 2 * ((P w).hit T s:ℂ) - 1 := by push_cast; rfl
    change _ = ‖(2 * ((P w).hit T s:ℂ) - 1)‖
    rw [← e,Complex.norm_real,Real.norm_eq_abs]
  have z (w : Ω) : |2*(P w).success T - 1| ≤ 𝔼 s, correlation (P w) T s := by
    have e := Finset.abs_expect_le Finset.univ (fun s => 2*(P w).hit T s - 1)
    simp_rw [eq] at e
    rw [Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const] at e
    exact e
  have v := Finset.abs_sum_le_sum_abs (fun w => μ.weight w * (2*(P w).success T - 1)) Finset.univ
  have g : |∑ w, μ.weight w * (2*(P w).success T - 1)| ≤
      ∑ w, μ.weight w * (𝔼 s, correlation (P w) T s) := by
    refine v.trans (Finset.sum_le_sum fun w _ => ?_)
    rw [abs_mul,abs_of_nonneg (μ.pos w)]
    exact mul_le_mul_of_nonneg_left (z w) (μ.pos w)
  simp only [mul_sub,mul_one,mul_left_comm (μ.weight _) 2,Finset.sum_sub_distrib,
    ← Finset.mul_sum,μ.total] at g
  exact g

theorem full (μ : Law Ω) (P : Ω → Full.Machine N Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (u : Regime k l (data N c) a S) (den : denominator (3*c) ≤ k)
    (hw : Fintype.card Q ≤ 2^S) (cap : T ≤ k*data N c) :
    |2 * Full.accuracy c μ P T - 1| ≤ ((2:ℝ)^a)⁻¹ := by
  let L := fun w => (P w).lift hc en
  have v := randomized μ L hc en u den hw cap
  rw [Full.accuracy_eq hc en]
  exact (absolute μ L T).trans v

end ProbeBounds.Time.Small
