module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The cubic failure recurrence of §4 of Local generators for polynomials of
growing degree. Explicit constants, including the linear depth window. -/
noncomputable section
@[expose] public section
namespace GrowingDegree
open Real

def failure : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _ + 1 => 1
  | r+1, t+1 => 1 - exp (-(6 * (1 - (1 - failure r t)^4)) - 2 * failure r (t+1)^3)
termination_by r _ => r

theorem failure_range (r t : ℕ) : 0 ≤ failure r t ∧ failure r t ≤ 1 := by
  induction r generalizing t with
  | zero => cases t <;> simp [failure]
  | succ r ih =>
    cases t with
    | zero => simp [failure]
    | succ t =>
      obtain ⟨h, k⟩ := ih t
      have l := pow_le_one₀ (n := 4) (sub_nonneg.mpr k) (sub_le_self (1:ℝ) h)
      have m := pow_nonneg (ih (t+1)).1 3
      rw [failure]
      exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)), sub_le_self _ (exp_pos _).le⟩

private theorem contract (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    1 - exp (-2 * u^3) ≤ 99/100 * u := by
  by_cases h : u ≤ 2/3
  · have h' : u^2 ≤ 4/9 := by nlinarith
    linarith [add_one_le_exp (-2 * u^3), mul_le_mul_of_nonneg_right h' hu]
  by_cases k : u ≤ 9/10
  · have pos := exp_pos (-2*u^3)
    have aux := add_one_le_exp (-2*u^3 + 1)
    rw [exp_add] at aux
    have low : 2 - 2*u^3 ≤ 3 * exp (-2*u^3) := by
      linarith [mul_le_mul_of_nonneg_left exp_one_lt_three.le pos.le]
    have poly : 2 ≤ 1 + u + u^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left poly (sub_nonneg.mpr hv)]
  have he : exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_pos 1, exp_one_lt_three]
  have hi : (1:ℝ)/9 ≤ exp (-2*u^3) := by
    refine le_trans ?_ (exp_monotone (show -2 ≤ -2*u^3 by linarith [pow_le_one₀ (n := 3) hu hv]))
    rw [exp_neg]
    exact one_div_le_one_div_of_le (exp_pos 2) he |>.trans_eq (one_div _)
  linarith


private theorem split_bound (r t : ℕ) :
    failure (r+1) (t+1) ≤ 24 * failure r t + (1 - exp (-2 * failure r (t+1)^3)) := by
  let a := 6 * (1 - (1 - failure r t)^4)
  let b := -2 * failure r (t+1)^3
  have ha : a ≤ 24 * failure r t := by
    unfold a
    linarith [show 0 ≤ (failure r t)^2 * ((failure r t - 2)^2 + 2) by positivity]
  have hb : exp b ≤ 1 := exp_le_one_iff.mpr (by
    unfold b
    linarith [pow_nonneg (failure_range r (t+1)).1 3])
  have ht := mul_le_mul_of_nonneg_right
    (show 1 - exp (-a) ≤ 24 * failure r t by linarith [add_one_le_exp (-a)]) (exp_pos b).le
  have hu := mul_le_mul_of_nonneg_left hb (show 0 ≤ 24 * failure r t from
    mul_nonneg (by norm_num) (failure_range r t).1)
  rw [failure, show -(6 * (1 - (1 - failure r t)^4)) - 2 * failure r (t+1)^3 =
    -a + b by unfold a b; ring, exp_add]
  change 1 - exp (-a) * exp b ≤ 24 * failure r t + (1 - exp b)
  linarith

theorem geometric (r t : ℕ) : failure r t ≤ exp (13*t - r/200) := by
  induction r generalizing t with
  | zero =>
    cases t with
    | zero => simp [failure]
    | succ t =>
      rw [failure]
      exact one_le_exp (by simp; positivity)
  | succ r ih =>
    cases t with
    | zero => rw [failure]; exact (exp_pos _).le
    | succ t =>
      let y : ℝ := 13 * t - r/200
      have h : (4800:ℝ) ≤ exp 13 := by
        have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) exp_one_gt_two.le 13
        rw [← exp_nat_mul] at h'
        norm_num at h'
        linarith
      have h1 : 24 * exp y ≤ 1/200 * exp (y+13) := by
        rw [exp_add]
        linarith [mul_le_mul_of_nonneg_left h (exp_pos y).le]
      have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-(1/200))) (exp_pos (y+13)).le
      rw [← exp_add] at h2
      have h3 : failure r (t+1) ≤ exp (y+13) := by
        convert ih (t+1) using 2
        unfold y
        push_cast
        ring
      have h4 : failure r t ≤ exp y := ih t
      have h5 := contract _ (failure_range r (t+1)).1 (failure_range r (t+1)).2
      refine (split_bound r t).trans ?_
      rw [show 13*((↑(t+1 : ℕ)):ℝ) - ↑(r+1 : ℕ)/200 = y + 13 + -(1/200) by
        unfold y; push_cast; ring]
      linarith


private theorem absorb (x : ℝ) : 26 * exp (x - 5) ≤ exp x := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) exp_one_gt_two.le 5
  rw [← exp_nat_mul] at h
  norm_num at h
  calc
    _ ≤ exp 5 * exp (x - 5) := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Each nonzero branch pays at most one unit of depth per non-cubic step. -/
theorem amplify (r s t : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (budget : 13*t + 5*s + z ≤ (r:ℝ)/200) :
    failure (r+s) t ≤ exp (-z * 3^(s-t)) := by
  induction s generalizing t z with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_sub, pow_zero, mul_one]
    push_cast at budget
    exact (geometric r t).trans (exp_monotone (by linarith))
  | succ s ih =>
    cases t with
    | zero => rw [failure]; exact (exp_pos _).le
    | succ t =>
      push_cast at budget
      have ha := ih t (z+5) (by linarith) (by linarith)
      have hb := ih (t+1) (z+5) (by linarith) (by push_cast; linarith)
      rw [Nat.succ_sub_succ_eq_sub]
      have h1 : (1:ℝ) ≤ 3^(s-t) := one_le_pow₀ (by norm_num)
      have h2 : (3:ℝ)^(s-t) ≤ 3^(s-(t+1)) * 3 := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have left : failure (r+s) t ≤ exp (-z * 3^(s-t) - 5) :=
        ha.trans (exp_monotone (by linarith))
      have right : failure (r+s) (t+1)^3 ≤ exp (-z * 3^(s-t) - 5) := by
        refine (pow_le_pow_left₀ (failure_range _ _).1 hb 3).trans ?_
        rw [← exp_nat_mul]
        apply exp_monotone
        push_cast
        linarith [mul_le_mul_of_nonneg_left h2 hz]
      refine le_trans ?_ (absorb (-z * 3^(s-t)))
      rw [← Nat.add_assoc]
      linarith [split_bound (r+s) t, add_one_le_exp (-2 * failure (r+s) (t+1)^3)]

/-- Section 4, with β = 1/10000 and c = 1/4000. -/
theorem double_exponential (h t : ℕ) (hh : 10000 ≤ h) (ht : 10000*t ≤ h) :
    failure h t ≤ exp (-exp ((h:ℝ)/4000)) := by
  let s := h / 2000
  have budget : 2600*t + 1000*s + 200 ≤ h-s := by unfold s; omega
  have depth : h ≤ 4000*(s-t) := by unfold s; omega
  have b : 13*(t:ℝ) + 5*s + 1 ≤ (↑(h-s) : ℝ)/200 := by
    have e : 2600*(t:ℝ) + 1000*s + 200 ≤ ↑(h-s) := by exact_mod_cast budget
    linarith
  have a := amplify (h-s) s t 1 (by norm_num) b
  rw [Nat.sub_add_cancel (by unfold s; omega : s ≤ h)] at a
  refine a.trans (exp_monotone ?_)
  rw [neg_one_mul, neg_le_neg_iff]
  have e : (h:ℝ) ≤ 4000*↑(s-t) := by exact_mod_cast depth
  calc
    _ ≤ exp (↑(s-t) * 1) := exp_monotone (by linarith)
    _ = exp 1 ^ (s-t) := exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _

end GrowingDegree
