module

public import AndreevRoughCutoff
public import AndreevSecondMoment

/-! # The global main term for rough integers

Summing over the reduced classes removes the congruence condition
because the roughness threshold includes all factors of the modulus.
The two contributions then combine before estimation.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset
open ArithmeticFunction (vonMangoldt)

theorem ell_pos (n : ℕ) : 0 ≤ ell n := log_nat n

theorem ell_inc : Monotone ell := Moments.log_rise

theorem retained_size (Y n : ℕ) : partialSum (retained Y) n ≤ 15 * ell n := by
  apply bound15 _ (ell_pos n) _ (retained_upper Y n)
  · simp [retained, coefficient]
  · intro hn
    have le : Real.log 2 ≤ ell n := by
      have aux := ell_inc hn
      simpa only [ell, Nat.cast_ofNat] using aux
    linarith only [le, Real.log_two_gt_d9]

theorem rough_second (Y n : ℕ) :
    |doubleSum ell (retained Y) n - ell n^2| ≤ 16 * (2 * ell Y + 16) * ell n := by
  apply double_main (by linarith only [ell_pos Y]) (ell_pos n)
    (retained_pos Y) (retained_size Y n)
  · rw [abs_le]
    constructor <;> linarith only [ell_pos Y, retained_lower Y n, retained_upper Y n]
  · intro i hi
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    obtain ⟨low,high⟩ := quotient_log hl hr
    rw [abs_le]
    constructor <;> linarith only [ell_pos Y, low, high, retained_upper Y (n/i),
      retained_lower Y (n/i)]

variable {k Y : ℕ}

theorem sum_all_classes (large : step k ≤ Y) (n : ℕ) :
    ∑ a : GroupAt k, harmonic Y n a twoFactors = doubleSum ell (retained Y) n := by
  rw [harmonic_total large]
  change partialSum (coefficient Y (factors ell (fun m => vonMangoldt m))) n = _
  rw [funext (coefficient_factors Y ell (fun m => vonMangoldt m))]
  exact sum_factors ell (retained Y) n

theorem global_estimate (large : step k ≤ Y) {A : ℝ} (size : ell Y ≤ A * logStep k)
    (n : ℕ) :
    |(∑ a : GroupAt k, harmonic Y n a twoFactors) - (Real.log n)^2| ≤
      (32*A + 256) * logStep k * Real.log n := by
  rw [sum_all_classes large]
  apply (rough_second Y n).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [size, logStep_one k]) (ell_pos n)

end Andreev.Tower
end
