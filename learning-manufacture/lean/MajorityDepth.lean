module

public import FibreComparison
public import Mathlib.Tactic.Positivity

/-! Amplifying a majority of random input bits. With independent copies
at each ternary gate, the error follows u ↦ 3u²−2u³. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Depth

def nextError (u : ℝ) := 3*u^2 - 2*u^3
def err (p : ℝ) : ℕ → ℝ
  | 0 => p
  | t+1 => nextError (err p t)

variable {p : ℝ}

theorem range (hp : 0 ≤ p) (h : p ≤ 1/2) (t : ℕ) :
    0 ≤ err p t ∧ err p t ≤ 1/2 := by
  induction t with
  | zero => exact ⟨hp,h⟩
  | succ t ih =>
    obtain ⟨lo,hi⟩ := ih
    rw [err,nextError]
    have aux := mul_nonneg (sq_nonneg (err p t)) (show 0 ≤ 3-2*err p t by linarith)
    have down := mul_nonneg (mul_nonneg lo (show 0 ≤ 1-err p t by linarith))
      (show 0 ≤ 1-2*err p t by linarith)
    constructor <;> linarith

theorem boost (hp : 0 ≤ p) (h : p ≤ 1/2) (t : ℕ) :
    err p t ≤ 1/4 ∨ (5/4)^t * (1/2-p) ≤ 1/2-err p t := by
  induction t with
  | zero => right; simp [err]
  | succ t ih =>
    obtain ⟨lo,hi⟩ := range hp h t
    rw [err,nextError]
    by_cases small : err p t ≤ 1/4
    · left
      have := mul_nonneg (mul_nonneg lo (show 0 ≤ 1-err p t by linarith))
        (show 0 ≤ 1-2*err p t by linarith)
      linarith
    right
    have bias := ih.resolve_left small
    have aux := mul_nonneg (mul_nonneg (show 0 ≤ err p t-1/4 by linarith)
      (show 0 ≤ 1/2-err p t by linarith)) (show 0 ≤ 2-2*err p t by linarith)
    rw [pow_succ]
    linarith [mul_nonneg (show 0 ≤ 1/2-err p t by linarith)
      (show 0 ≤ 1/4-err p t/2 by linarith)]

theorem warm (L : ℕ) (hp : 0 ≤ p) (gap : 1 ≤ (2:ℝ)^L * (1-2*p)) :
    3*err p (4*L+1) ≤ 1/2 := by
  have pos : 0 < (2:ℝ)^L := by positivity
  have h : p ≤ 1/2 := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg pos (show 1-2*p < 0 by linarith)]
  obtain ⟨lo,hi⟩ := range hp h (4*L)
  have s : err p (4*L) ≤ 1/4 := by
    rcases boost hp h (4*L) with a | b
    · exact a
    have e : (2:ℝ)^L ≤ (5/4)^(4*L) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ 1/2-p by linarith)]
  rw [err,nextError]
  have aux := mul_nonneg (show 0 ≤ 1/4-err p (4*L) by linarith)
    (show 0 ≤ 5/8 + (5/2)*err p (4*L) - 2*err p (4*L)^2 by nlinarith)
  linarith

theorem amplify (L : ℕ) (hp : 0 ≤ p) (gap : 1 ≤ (2:ℝ)^L * (1-2*p)) (t : ℕ) :
    3*err p (4*L+1+t) ≤ (1/2:ℝ)^(2^t : ℕ) := by
  have h : p ≤ 1/2 := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg (show 0 < (2:ℝ)^L by positivity)
      (show 1-2*p < 0 by linarith)]
  induction t with
  | zero => simpa using warm L hp gap
  | succ t ih =>
    rw [← Nat.add_assoc,err,nextError,pow_succ 2, pow_mul]
    have lo := (range hp h (4*L+1+t)).1
    linarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) lo) ih 2,
      pow_nonneg lo 3]

end GrowingDegree.Depth
