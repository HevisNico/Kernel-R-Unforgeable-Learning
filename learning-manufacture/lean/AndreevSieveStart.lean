module

public import AndreevSieveWeights

/-! # The initial weighted discrepancy

Below q 2^128 each class contains at most 2^128 + 1 integers.
Above that point the weight decreases, so the two endpoint errors
in the unsieved counts suffice by partial summation.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower.Sieve
open Finset

variable {k i j u v : ℕ}

theorem weight_falls (hi : 0 < i) (le : i ≤ j) (high : 32 ≤ height k i) :
    weight k j ≤ weight k i := by
  have hp : 0 < height k i := by linarith only [high]
  have ip : 0 < (i:ℝ) := by exact_mod_cast hi
  have jp : 0 < (j:ℝ) := by exact_mod_cast hi.trans_le le
  have inc := height_mono k le
  let d := (height k j - height k i)/32
  have bd : height k j / height k i ≤ Real.exp d := by
    refine le_trans ?_ (Real.add_one_le_exp d)
    rw [div_le_iff₀ hp]
    unfold d
    linarith only [mul_nonneg (sub_nonneg.mpr inc) (sub_nonneg.mpr high)]
  have pow := pow_le_pow_left₀ (div_nonneg (hp.le.trans inc) hp.le) bd 32
  have eq : ((32:ℕ):ℝ) * d = ell j - ell i := by
    unfold d height
    push_cast
    ring
  rw [div_pow, ← Real.exp_nat_mul, eq, ell, ell, Real.exp_sub, Real.exp_log jp,
    Real.exp_log ip, div_le_div_iff₀ (pow_pos hp _) ip] at pow
  rw [weight, weight, div_le_div_iff₀ jp ip, mul_comm _ (j:ℝ)]
  exact pow

theorem class_limit (a : GroupAt k) (le : u ≤ v) (lim : v ≤ cut k 2) :
    (withinClass a u v).card ≤ 2^128 + 1 := by
  have bd : (v+1) / step k < 2^128 + 1 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt (step_large k)),add_mul,one_mul,
      mul_comm _ (step k)]
    unfold cut at lim
    have := step_large k
    omega
  have := within_card a le
  have := (before_bounds a (v+1)).2
  omega

theorem early_point (lo : step k ≤ i) (hi : i ≤ cut k 2) :
    classCount k * weight k i ≤ 128^32 := by
  have ip : 0 < (i:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (step_large k)).trans_le lo
  have h := height_mono k hi
  rw [cut_height k (by decide : 0 < 2)] at h
  have two : ell 2 ≤ 1 := by
    rw [ell, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have count : classCount k ≤ (i:ℝ) := (classCount_le k).trans (by exact_mod_cast lo)
  apply (mul_le_mul_of_nonneg_right count (weight_pos k i)).trans
  rw [weight,mul_div_cancel₀ _ ip.ne']
  exact pow_le_pow_left₀ (height_pos lo) (by linarith only [h,two]) _

theorem early_mass (a : GroupAt k) (lo : step k ≤ u) (hi : u ≤ v) (lim : v ≤ cut k 2) :
    mass 1 a (weight k) u v ≤ (2^128+1)*128^32 := by
  rw [unsieved,mul_sum]
  calc
    _ ≤ ∑ _m ∈ withinClass a u v, (128:ℝ)^32 := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      exact early_point (lo.trans hl.le) (hr.trans lim)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact_mod_cast class_limit a hi lim

theorem late_mass (a b : GroupAt k) (lo : cut k 2 ≤ u) (hi : u ≤ v) :
    |mass 1 a (weight k) u v - mass 1 b (weight k) u v| ≤ 2*128^32 := by
  have qr := cut_large k (by decide : 0 < 2)
  have cp := (Nat.zero_lt_of_lt (step_large k)).trans_le qr
  have high : 32 ≤ height k (cut k 2) := by
    rw [cut_height k (by decide : 0 < 2), ell, Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  have dec (i : ℕ) (gt : u < i) : weight k (i+1) ≤ weight k i :=
    weight_falls (Nat.zero_lt_of_lt gt) (Nat.le_succ i)
      (high.trans (height_mono k (lo.trans gt.le)))
  have top := weight_falls cp (lo.trans (Nat.le_succ u)) high
  have bd := weighted (initial_osc (K := ℝ) k) (by positivity) (weight k)
    (qr.trans lo) hi _ (fun i _ => weight_pos k i) dec top a b
  simp only [mul_one] at bd
  apply bd.trans
  rw [mul_left_comm,mul_comm (weight k (cut k 2))]
  exact mul_le_mul_of_nonneg_left (early_point qr le_rfl) (by norm_num)

def constant : ℝ := (2^128 + 1000000) * 128^32

theorem Osc.mono {z : ℕ} {w : ℕ → ℝ} {B D : ℝ} (h : Osc k z w B) (le : B ≤ D) :
    Osc k z w D := fun u v hu hv a b => (h u v hu hv a b).trans le

theorem start (k : ℕ) : Osc k 1 (weight k) constant := by
  have early (u v : ℕ) (lo : step k ≤ u) (hi : u ≤ v) (lim : v ≤ cut k 2)
      (a b : GroupAt k) : |mass 1 a (weight k) u v - mass 1 b (weight k) u v| ≤
        (2^128+1)*128^32 := by
    have pos (c : GroupAt k) : 0 ≤ mass 1 c (weight k) u v :=
      mass_pos (fun i _ => weight_pos k i) c
    rw [abs_le]
    constructor <;> linarith only [early_mass a lo hi lim,early_mass b lo hi lim,pos a,pos b]
  exact (combine (by norm_num) (by norm_num) early
    (fun _ _ lo hi a b => late_mass a b lo hi)).mono (by norm_num [constant])

end Andreev.Tower.Sieve
end
