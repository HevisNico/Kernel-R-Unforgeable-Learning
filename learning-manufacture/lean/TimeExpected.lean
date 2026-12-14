module

public import TimeBound

/-! Variable running time. After halting the answer must remain fixed.
Truncation preserves the state space and loses at most mean/(T+1). -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open Binary
open scoped BigOperators Classical

structure Stopped (N c : ℕ) (Q : Type) where
  program : Strategy N c Q
  time : Words N c → Input N c → ℕ
  stable : ∀ s x t, time s x ≤ t → program.answer t s x = program.answer (time s x) s x

variable {N c : ℕ} {Q Ω : Type} [Fintype Ω]

def Stopped.hit (P : Stopped N c Q) (s : Words N c) :=
  𝔼 x, if P.program.answer (P.time s x) s x = evaluate N c x s then (1:ℝ) else 0

def meanTime (μ : Law Ω) (P : Ω → Stopped N c Q) :=
  ∑ w, μ.weight w * (𝔼 s, 𝔼 x, ((P w).time s x : ℝ))

def stoppedSuccess (μ : Law Ω) (P : Ω → Stopped N c Q) :=
  ∑ w, μ.weight w * (𝔼 s, (P w).hit s)

theorem truncate (μ : Law Ω) (P : Ω → Stopped N c Q) (T : ℕ) :
    stoppedSuccess μ P ≤ success μ (fun w => (P w).program) T +
      meanTime μ P / (T+1:ℝ) := by
  let z := ((T:ℝ)+1)⁻¹
  have point (p : Stopped N c Q) (s : Words N c) (x : Input N c) :
      (if p.program.answer (p.time s x) s x = evaluate N c x s then (1:ℝ) else 0) ≤
      (if p.program.answer T s x = evaluate N c x s then (1:ℝ) else 0) + p.time s x * z := by
    by_cases h : p.time s x ≤ T
    · rw [p.stable s x T h]
      exact le_add_of_nonneg_right (by unfold z; positivity)
    have one : 1 ≤ (p.time s x:ℝ)*z := by
      unfold z
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast (show T+1 ≤ p.time s x by omega)
    split_ifs <;> linarith
  have avg (p : Stopped N c Q) (s : Words N c) :
      p.hit s ≤ p.program.hit T s + (𝔼 x, (p.time s x:ℝ))*z := by
    unfold Stopped.hit Strategy.hit
    rw [Finset.expect_mul,← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun x _ => point p s x
  rw [stoppedSuccess,success,meanTime,div_eq_mul_inv,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (μ.pos w)
  rw [Strategy.success,Finset.expect_mul,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ => avg (P w) s

theorem expected_time_space (c : ℕ) (hc : 4 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ R : ℕ, ∀ {N S : ℕ} {Q Ω : Type} [Fintype Q] [Fintype Ω]
      (μ : Law Ω) (P : Ω → Stopped N c Q), 1 ≤ S → Fintype.card Q ≤ 2^S →
      R*S ≤ N → 1/2 + ε ≤ stoppedSuccess μ P →
      a * N * Real.logb 2 ((N:ℝ)/S) ≤ meanTime μ P := by
  obtain ⟨a,ha,R,lower⟩ := time_space c hc (ε/2) (by positivity)
  refine ⟨ε/2*a,by positivity,R,?_⟩
  intro N S Q Ω _ _ μ P hs hw big good
  let T := ⌊meanTime μ P / (ε/2)⌋₊
  have pos : 0 ≤ meanTime μ P := Finset.sum_nonneg fun w _ => mul_nonneg (μ.pos w)
    (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by positivity)
  have tail : meanTime μ P / (T+1:ℝ) < ε/2 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have g : 1/2 + ε/2 ≤ success μ (fun w => (P w).program) T := by
    linarith [truncate μ P T]
  have u := lower μ _ hs hw big g
  have t : (T:ℝ) ≤ meanTime μ P / (ε/2) := Nat.floor_le (by positivity)
  rw [mul_assoc (ε/2) a,mul_assoc (ε/2)]
  exact (mul_le_mul_of_nonneg_left (u.trans t) (by positivity : 0 ≤ ε/2)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end ProbeBounds.Time
