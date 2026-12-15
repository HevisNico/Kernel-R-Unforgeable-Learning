module

public import MiddleBitWords
public import Mathlib.Tactic.Ring

/-! Smoothing by a dyadic interval. Uniform odd multipliers are parametrised
by b ↦ 2b+1. If the step generates the interval length, translating by one
loses and gains endpoints of equal average weight. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

variable {n r : ℕ}

def K (r : ℕ) (z : G n) : ℚ := 2^(n-r) * flag (z.val < 2^r)

def down (hr : r ≤ n) : G n →+* G r := ZMod.castHom (pow_dvd_pow 2 hr) _

theorem down_val (hr : r ≤ n) (z : G n) : down hr z = (z.val : G r) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z,map_natCast]

theorem flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

theorem K_nn (r : ℕ) (z : G n) : 0 ≤ K r z := mul_nonneg (by positivity) (flag_nn _)

theorem shift_avg (f : G n → ℚ) (a : G n) : (𝔼 z, f (z+a)) = 𝔼 z, f z :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem short_card {w : ℕ} (hw : w ≤ 2^n) :
    (univ.filter fun z : G n => z.val < w).card = w := by
  conv_rhs => rw [← card_range w]
  apply card_bij (fun z _ => z.val)
  · intro z hz
    exact mem_range.mpr (mem_filter.mp hz).2
  · intro a _ b _ he
    simpa using congrArg (fun k : ℕ => (k : G n)) he
  intro i hi
  have h := mem_range.mp hi
  have he := ZMod.val_natCast_of_lt (h.trans_le hw)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,he.symm ▸ h⟩,he⟩

theorem K_mean (hr : r ≤ n) : (𝔼 z : G n, K r z) = 1 := by
  unfold K
  rw [← mul_expect,flag_avg,short_card (Nat.pow_le_pow_right (by decide) hr),
    card_univ,ZMod.card]
  push_cast
  rw [← mul_div_assoc,← pow_add,Nat.sub_add_cancel hr,div_self (by positivity)]

theorem odd_unit (hn : 0 < n) (b : G n) : IsUnit (2*b+1) := by
  have h := (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2*b.val+1)
    Nat.prime_two hn).mpr (by omega)
  simpa using h

/-- Twice a difference not divisible by the window length generates that
length in the cyclic group. -/
theorem step_dvd (hr : r ≤ n) {h : G n} (hd : down hr h ≠ 0) :
    (2*h) ∣ (2:G n)^r := by
  have hp := Nat.gcd_dvd_right h.val (2^n)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp
  have hkr : k < r := by
    by_contra! hle
    apply hd
    rw [down_val,ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow 2 hle).trans (hk ▸ Nat.gcd_dvd_left h.val (2^n))
  have hg : h * h⁻¹ = 2^k := by rw [ZMod.mul_inv_eq_gcd,hk]; push_cast; rfl
  have hu : (2:G n)*h ∣ (2:G n)^(k+1) := by
    refine ⟨h⁻¹,?_⟩
    rw [mul_assoc,hg,pow_succ']
  exact hu.trans (pow_dvd_pow _ hkr)

private theorem K_step (hr : r < n) (z : G n) :
    K r (z+1) - K r z =
      2^(n-r) * (flag (z+1 = 0) - flag (z+1 = 2^r)) := by
  have hl : (2:ℕ)^r < 2^n := Nat.pow_lt_pow_right (by decide) hr
  have hp : 0 < (2:ℕ)^r := by positivity
  have hn : 1 < (2:ℕ)^n := by omega
  have hi : (1:G n).val = 1 := by rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn]
  have ha : (z+1).val = if z.val+1 < 2^n then z.val+1 else 0 := by
    rw [ZMod.val_add,hi]
    have := z.val_lt
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [show z.val + 1 = 2^n by omega, Nat.mod_self]
  have he : z+1 = 2^r ↔ (z+1).val = 2^r := by
    have hr' : ((2:G n)^r).val = 2^r := by
      simpa using ZMod.val_natCast_of_lt hl
    constructor
    · intro h; rw [h,hr']
    intro h
    simpa using congrArg (fun i : ℕ => (i : G n)) h
  unfold K
  rw [← ZMod.val_eq_zero,he,← mul_sub]
  congr 1
  unfold flag
  split at ha <;> split_ifs <;> first | omega | norm_num

theorem K_flat (hr : r < n) {h : G n} (hd : down hr.le h ≠ 0) (a : G n) :
    (𝔼 b : G n, K r (a + (2*b+1)*h)) = 1 := by
  obtain ⟨c,hc⟩ := step_dvd hr.le hd
  let f := fun z : G n => 𝔼 b : G n, K r (z+(2*b+1)*h)
  have step (z : G n) : f (z+1) = f z := by
    have hshift : (𝔼 b : G n, flag (z+(2*b+1)*h+1 = 0)) =
        𝔼 b : G n, flag (z+(2*b+1)*h+1 = 2^r) := by
      refine Fintype.expect_equiv (Equiv.addRight c) _ _ fun b => ?_
      change _ = flag (z+(2*(b+c)+1)*h+1 = 2^r)
      rw [hc,show z+(2*(b+c)+1)*h+1 = z+(2*b+1)*h+1 + 2*h*c by ring,
        add_eq_right]
    apply sub_eq_zero.mp
    unfold f
    rw [← expect_sub_distrib]
    calc
      _ = 𝔼 b : G n, 2^(n-r) * (flag (z+(2*b+1)*h+1 = 0) -
          flag (z+(2*b+1)*h+1 = 2^r)) := by
        refine expect_congr rfl fun b _ => ?_
        rw [show z+1+(2*b+1)*h = z+(2*b+1)*h+1 by ring,K_step hr]
      _ = 0 := by rw [← mul_expect,expect_sub_distrib,hshift,sub_self,mul_zero]
  have flat (z : G n) : f z = f 0 := by
    obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective z
    induction i with
    | zero => rw [Nat.cast_zero]
    | succ i ih => rw [Nat.cast_succ,step,ih]
  change f a = 1
  calc
    _ = 𝔼 z, f z := by simp_rw [flat]; rw [Fintype.expect_const]
    _ = 1 := by
      unfold f
      rw [expect_comm]
      simp_rw [shift_avg (K r),K_mean hr.le]
      exact Fintype.expect_const _

private theorem K_separate (hr : r < n) {h : G n} (hd : down hr.le h = 0)
    (hne : h ≠ 0) (z b : G n) : K r z * K r (z+(2*b+1)*h) = 0 := by
  by_cases hz : z.val < 2^r
  · have hnot : ¬ (z+(2*b+1)*h).val < 2^r := by
      intro ht
      have he : down hr.le (z+(2*b+1)*h) = down hr.le z := by
        rw [map_add,map_mul,hd,mul_zero,add_zero]
      rw [down_val,down_val] at he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt ht,ZMod.val_natCast_of_lt hz] at hv
      have ha : z+(2*b+1)*h = z := by simpa using congrArg (fun i : ℕ => (i : G n)) hv
      exact hne ((odd_unit (by omega) b).mul_right_inj.mp (by rw [mul_zero,add_eq_left.mp ha]))
    simp [K,flag,hnot]
  simp [K,flag,hz]

/-- The three overlap regimes, before averaging over the two free words. -/
theorem kernel_pair (hr : r < n) (h : G n) :
    (𝔼 b : G n, 𝔼 z : G n, K r z * K r (z+(2*b+1)*h)) =
      2^(n-r) * flag (h = 0) + (1 - flag (down hr.le h = 0)) := by
  by_cases he : h = 0
  · subst h
    have hs (z : G n) : K r z * K r z = 2^(n-r) * K r z := by
      unfold K flag
      split <;> ring
    simp only [mul_zero,add_zero,hs,← mul_expect,K_mean hr.le,Fintype.expect_const,map_zero]
    simp [flag]
  by_cases hd : down hr.le h = 0
  · simp only [K_separate hr hd he,expect_const_zero]
    simp [flag,he,hd]
  rw [expect_comm]
  simp_rw [← mul_expect,K_flat hr hd,mul_one,K_mean hr.le]
  simp [flag,he,hd]

end MiddleBit
