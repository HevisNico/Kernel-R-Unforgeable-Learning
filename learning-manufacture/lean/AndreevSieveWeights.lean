module

public import AndreevSieveScales

/-! # A logarithmic weight stable under removal of a prime

The logarithm is measured from the modulus q. Above q z^128 removing
a factor p ≤ z multiplies the weight by a decreasing function bounded
by 2/p. The exponent 32 leaves room for contraction at the next level.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower.Sieve
open Finset

def height (k i : ℕ) := ell i - logStep k
def weight (k i : ℕ) := height k i ^ 32 / i
def cut (k z : ℕ) := step k * z^128
def ratio (k p i : ℕ) := (p:ℝ)⁻¹ * (1 + ell p / height k i)^32

variable {k i j z p u v : ℕ}

theorem weight_pos (k i : ℕ) : 0 ≤ weight k i :=
  div_nonneg (Even.pow_nonneg (by decide : Even 32) _) (Nat.cast_nonneg _)

theorem height_mono (k : ℕ) : Monotone (height k) :=
  fun _ _ h => sub_le_sub_right (ell_inc h) _

theorem height_pos (hi : step k ≤ i) : 0 ≤ height k i := sub_nonneg.mpr (ell_inc hi)

theorem height_mul (k : ℕ) (hp : 0 < p) (hi : 0 < i) :
    height k (p*i) = ell p + height k i := by
  unfold height ell
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hi.ne')]
  ring

theorem cut_height (k : ℕ) (hz : 0 < z) : height k (cut k z) = 128 * ell z := by
  unfold height cut ell logStep
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne (step k)))
    (Nat.cast_ne_zero.mpr (Nat.pow_pos hz).ne'), Nat.cast_pow, Real.log_pow]
  push_cast
  ring

theorem cut_large (k : ℕ) (hz : 0 < z) : step k ≤ cut k z :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos hz)

theorem ratio_pos (k p i : ℕ) : 0 ≤ ratio k p i :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Even.pow_nonneg (by decide : Even 32) _)

theorem ratio_mono (p : ℕ) (hi : 0 < height k i) (le : i ≤ j) :
    ratio k p j ≤ ratio k p i := by
  have pos := div_nonneg (ell_pos p) (hi.trans_le (height_mono k le)).le
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg p))
  apply pow_le_pow_left₀ (add_nonneg zero_le_one pos)
  exact add_le_add_right (div_le_div_of_nonneg_left (ell_pos p) hi (height_mono k le)) 1

theorem ratio_eq (hp : 0 < p) (hi : 0 < i) (h : 0 < height k i) :
    weight k (p*i) = ratio k p i * weight k i := by
  have e : (1 + ell p / height k i) * height k i = ell p + height k i := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ h.ne', add_comm]
  unfold ratio weight
  rw [height_mul k hp hi, ← e, mul_pow, Nat.cast_mul, div_eq_mul_inv, mul_inv, div_eq_mul_inv
    (height k i ^ 32)]
  ring

theorem height_after (hu : cut k z ≤ u) (hp : p.Prime) (le : p ≤ z) (hi : u/p < i) :
    0 < height k i ∧ 127 * ell p ≤ height k i := by
  have pos := Nat.zero_lt_of_lt hi
  have pr : cut k z ≤ p*i :=
    hu.trans (by rw [mul_comm]; exact ((Nat.div_lt_iff_lt_mul hp.pos).mp hi).le)
  have bd := height_mono k pr
  rw [cut_height k (hp.pos.trans_le le), height_mul k hp.pos pos] at bd
  have lp : 0 < ell p := Real.log_pos (by exact_mod_cast hp.one_lt)
  constructor <;> linarith only [bd,lp,ell_inc le]

theorem ratio_bound (hp : 0 < height k i) (le : 127 * ell p ≤ height k i) :
    ratio k p i ≤ 2 * (p:ℝ)⁻¹ := by
  have h : 1 + ell p / height k i ≤ 128/127 := by
    have d : ell p / height k i ≤ 1/127 := (div_le_iff₀ hp).mpr (by linarith only [le])
    linarith only [d]
  rw [ratio, mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg p))
  exact (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (ell_pos p) hp.le)) h 32).trans
    (by norm_num)

theorem remove_weight {B : ℝ} (bp : 0 ≤ B) (h : Osc k (p-1) (weight k) B)
    (hu : cut k z ≤ u) (hv : u ≤ v) (hp : p.Prime) (le : p ≤ z) (a b : GroupAt k) :
    |mass (p-1) a (fun i => weight k (p*i)) (u/p) (v/p) -
      mass (p-1) b (fun i => weight k (p*i)) (u/p) (v/p)| ≤ 2 * B * (p:ℝ)⁻¹ := by
  have lo : step k ≤ u/p := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    exact (Nat.mul_le_mul_left _ (le.trans (Nat.le_self_pow (by decide : 128 ≠ 0) z))).trans hu
  have eq (x : GroupAt k) :
      mass (p-1) x (fun i => weight k (p*i)) (u/p) (v/p) =
        mass (p-1) x (fun i => ratio k p i * weight k i) (u/p) (v/p) := by
    apply sum_congr rfl
    intro i hi
    have gt := (mem_Ioc.mp hi).1
    have e := ratio_eq hp.pos (Nat.zero_lt_of_lt gt) (height_after hu hp le gt).1
    simp only [term, e]
  have bd := height_after hu hp le (Nat.lt_succ_self _)
  rw [eq, eq, mul_right_comm (2:ℝ)]
  exact weighted h bp (ratio k p) lo (Nat.div_le_div_right hv) _ (fun i _ => ratio_pos k p i)
    (fun i hi => ratio_mono p (height_after hu hp le hi).1 (Nat.le_succ i))
    (ratio_bound bd.1 bd.2) a b

end Andreev.Tower.Sieve
end
