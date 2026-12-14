module

public import PinGeometry
public import TriSumRouting

/-! The collision and simultaneous pin estimates vanish at the
logarithmic radius used for routing. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Filter
open scoped BigOperators Topology

theorem height_grows : Tendsto (fun n => height n + 1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^(512*b))] with n hn
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  unfold height
  omega

private theorem scale_bounds {n R : ℕ} (hn : 5 ≤ n)
    (room : 15*(R+1) ≤ Nat.log 2 n) :
    5*64^(R+1)/(128:ℝ)^(R+1) + 100*((128:ℝ)^(R+1))^2/n ≤
      105*(1/2:ℝ)^(R+1) ∧
    (1+50*(64:ℝ)^(R+1+(R+1)+1))/n ≤ 3201*(1/2:ℝ)^(R+1) := by
  let k := R+1
  have h : (2:ℝ)^(15*k) ≤ (n:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) room).trans
      (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have p : 0 < (n:ℝ) := by positivity
  have a : ((128:ℝ)^k)^2 / n ≤ (1/2:ℝ)^k := by
    rw [one_div,inv_pow,le_inv_comm₀ (by positivity) (by positivity)]
    rw [inv_div,le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h
    rw [show (128:ℝ) = 2^7 by norm_num,← pow_mul,← pow_mul,← pow_add]
    congr 1; omega
  have b : 5*(64:ℝ)^k/128^k = 5*(1/2:ℝ)^k := by
    rw [mul_div_assoc,← div_pow,show (64:ℝ)/128 = 1/2 by norm_num]
  constructor
  · rw [mul_div_assoc 100]
    change 5*(64:ℝ)^k/128^k + 100*((128^k)^2/n) ≤ 105*(1/2:ℝ)^k
    linarith
  calc
    _ ≤ 3201*((128:ℝ)^k)^2/n := by
      refine div_le_div_of_nonneg_right ?_ p.le
      change 1 + 50 * (64:ℝ)^(k+k+1) ≤ _
      rw [pow_succ,pow_add,← sq]
      have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) (by norm_num : (64:ℝ) ≤ 128) k
      linarith [pow_le_pow_left₀ (by positivity) g 2,
        one_le_pow₀ (n := 2) (one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 128))]
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left a (by norm_num)

def unsound (n : ℕ) := 𝔼 H : Host n (2*n), flag (¬ Sound H (height n))

theorem geometry_limit : Tendsto unsound atTop (𝓝 0) := by
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp height_grows
  have lim := decay.const_mul (2*penalty*105 + 2*penalty^2*3201)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · exact Eventually.of_forall fun _ => Finset.expect_nonneg fun _ _ => flag_nonneg _
  filter_upwards [eventually_ge_atTop 5,parameters] with n hn par
  have hh := par.2.1
  have room : 15*(height n + 1) ≤ Nat.log 2 n := by unfold height at *; omega
  obtain ⟨a,b⟩ := scale_bounds hn room
  have c : 0 ≤ penalty := Nat.cast_nonneg _
  refine (sound_risk hn (height n) (by positivity : 0 < (128:ℝ)^(height n+1))).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*penalty))
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*penalty^2))).trans_eq ?_
  simp only [Function.comp_apply]
  ring

end GrowingDegree.TriSum
