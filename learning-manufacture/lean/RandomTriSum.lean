module

public import HostRouting

/-! Theorem A, random part. The public host consists of 2n independent
ordered injective rows. The probability of any violating pin and test
tends to zero. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Oriented Filter
open scoped BigOperators Topology

private theorem violation {n d R : ℕ} (H : Host n (2*n)) (hd : 2 ≤ d)
    (hk : 2 ≤ n / scale^2) (rate : (2*n:ℝ)*(1/2)^d ≤ target eta n / 2) :
    flag (¬ Fools H d (target eta n)) ≤
      flag (¬ Clear H (n / scale^2)) + flag (¬ Sound H R) + (2/target eta n)*budget H R d := by
  have p := target_pos eta n
  have g : 0 ≤ budget H R d := mul_nonneg (by positivity) (Marked.cost_nn _ _ _)
  have nn : 0 ≤ (2/target eta n)*budget H R d := by positivity
  have u := flag_nonneg (¬ Clear H (n / scale^2))
  have v := flag_nonneg (¬ Sound H R)
  have one : flag (¬ Fools H d (target eta n)) ≤ 1 := by unfold flag; split <;> norm_num
  by_cases h : Clear H (n / scale^2)
  · by_cases s : Sound H R
    · by_cases a : budget H R d ≤ target eta n / 2
      · have ok : Fools H d (target eta n) :=
          fun pin T t => (good_host s h hk hd pin T t).trans (by linarith)
        rw [show flag (¬ Fools H d (target eta n)) = 0 by simp [flag,ok]]
        linarith
      have c : 1 ≤ (2/target eta n)*budget H R d := by
        rw [div_mul_eq_mul_div,le_div_iff₀ p,one_mul]; linarith
      linarith
    rw [show flag (¬ Sound H R) = 1 by simp [flag,s]]
    linarith
  rw [show flag (¬ Clear H (n / scale^2)) = 1 by simp [flag,h]]
  linarith

theorem random_A : Tendsto (miss eta) atTop (𝓝 0) := by
  have pos : 0 < eta := by unfold eta; norm_num
  have small : eta ≤ 1/4096000 := by unfold eta; norm_num
  have decay := (tendsto_const_div_atTop_nhds_zero_nat (2*(scale:ℝ)^3)).add
    geometry_limit |>.add (tendsto_const_div_atTop_nhds_zero_nat (12:ℝ))
  rw [zero_add,zero_add] at decay
  have hd : Tendsto (fun n : ℕ => (n:ℝ)^eta) atTop atTop :=
    (tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay ?_ ?_
  · exact Eventually.of_forall fun _ => Finset.expect_nonneg fun _ _ => flag_nonneg _
  filter_upwards [eventually_ge_atTop 10,hybrid_rate pos,tree_rate pos small,parameters,
    hd.eventually (eventually_ge_atTop 2),eventually_ge_atTop (2*scale^2)]
      with n hn hy tr par hd' big
  have deg : 2 ≤ degree eta n := Nat.le_floor (by simpa using hd')
  have hk := (Nat.le_div_iff_mul_le (by unfold scale; decide : 0 < scale^2)).mpr big
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun H _ => violation (R := height n) H deg hk hy)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,← Finset.mul_expect]
  refine add_le_add (add_le_add (clear_risk hn (Nat.mul_div_le n _)) le_rfl) ?_
  refine (mul_le_mul_of_nonneg_left (budget_mean (by omega : 5 ≤ n) _ _)
    (div_nonneg (by norm_num) (target_pos _ _).le)).trans ?_
  have h := tr _ _ par.2.1 par.2.2.1 par.2.2.2
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 12)).trans_eq (by ring))

/-- The two positive exponents of the random-host assertion. -/
theorem random_exponents : ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧
    Tendsto (fun n : ℕ => 𝔼 H : Host n (2*n),
      flag (¬ Fools H (degree η n) (Real.exp (-((n:ℝ)^γ))))) atTop (𝓝 0) :=
  ⟨eta,eta/2,by unfold eta; norm_num,by unfold eta; norm_num,random_A⟩

end GrowingDegree.TriSum
