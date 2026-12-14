module

public import CubicFailure
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp

/-! Theorem A. Absorb the hybrid cost and the polynomial loss in
de-Poissonisation into a common stretched exponential. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Real Filter

def degree (η : ℝ) (n : ℕ) := ⌊(n:ℝ)^η⌋₊
def target (η : ℝ) (n : ℕ) := exp (-((n:ℝ)^(η/2)))

theorem target_pos (η : ℝ) (n : ℕ) : 0 < target η n := exp_pos _

private theorem slack {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(η/2) + 4*log n + 4 ≤ (degree η n : ℝ)/2 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(η/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_atTop (half_pos hη)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 12),
    tendsto_natCast_atTop_atTop.eventually hl] with n hn h hlog
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  change ‖log (n:ℝ)‖ ≤ 1 * ‖(n:ℝ)^(η/2)‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hn'),
    abs_of_nonneg (by positivity), one_mul] at hlog
  have he : (n:ℝ)^(η/2) * (n:ℝ)^(η/2) = (n:ℝ)^η := by
    rw [← Real.rpow_add hp,add_halves]
  have hu := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)^(η/2) by positivity)
  rw [he] at hu
  unfold degree
  linarith [Nat.lt_floor_add_one ((n:ℝ)^η)]

private theorem half_power (d : ℕ) : (1/2:ℝ)^d ≤ exp (-(d:ℝ)/2) := by
  have h : (1/2:ℝ) ≤ exp (- (1/2)) := by
    rw [exp_neg,one_div (2:ℝ)]
    have he : exp (2:ℝ)⁻¹ ≤ 2 := by
      have hh := exp_add (2:ℝ)⁻¹ (2:ℝ)⁻¹
      norm_num at hh
      nlinarith [exp_one_lt_three]
    exact (inv_le_inv₀ (by norm_num) (exp_pos _)).mpr he
  rw [show -(d:ℝ)/2 = (d:ℝ)* -(1/2) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) h _

theorem hybrid_rate {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (2*n:ℝ)*(1/2)^degree η n ≤ target η n/2 := by
  filter_upwards [slack hη,eventually_ge_atTop 1] with n hs hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ = 4 * (n:ℝ) * (1/2)^degree η n := by ring
    _ ≤ exp 4 * exp (log n) * exp (-(degree η n:ℝ)/2) := by
      rw [exp_log hp]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 4]) hp.le)
        (half_power _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add]
      exact exp_monotone (by linarith [log_nonneg hn'])

theorem tree_rate {η : ℝ} (hη : 0 < η) (small : η ≤ 1/4096000) :
    ∀ᶠ n : ℕ in atTop, ∀ h t : ℕ, 10000 ≤ h → 10000*t ≤ h → log n ≤ 1024*h →
      2 * (n:ℝ)^3 * failure h t / target η n ≤ 1/n := by
  filter_upwards [slack hη,eventually_ge_atTop 1] with n hs hn h t hh ht hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hb : (degree η n:ℝ) ≤ exp ((h:ℝ)/4000) := by
    refine (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^η)).trans ?_
    rw [Real.rpow_def_of_pos hp]
    exact exp_monotone (by linarith [mul_le_mul_of_nonneg_left small (log_nonneg hn')])
  rw [div_le_div_iff₀ (target_pos _ _) hp,one_mul]
  calc
    _ = 2 * (n:ℝ)^4 * failure h t := by ring
    _ ≤ exp 4 * exp (4 * log n) * exp (-exp ((h:ℝ)/4000)) := by
      rw [show (4:ℝ) * log n = ((4:ℕ):ℝ)*log n by norm_num,exp_nat_mul,exp_log hp]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 4]) (by positivity))
        (double_exponential h t hh ht) (failure_range _ _).1 (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add]
      exact exp_monotone (by linarith [show (0:ℝ) ≤ degree η n by positivity])

end GrowingDegree.TriSum
