module

public import LeakDefs

/-! Walsh analysis on the sign cube of the reads, indexed by subsets: parities are
orthogonal in both directions, every function is the sum of its parities, and
Parseval holds. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

variable {ι : Type}

theorem sign_mul_self (a : F) : sign a * sign a = 1 := by
  rw [← sign_add, double_zero, sign_zero]

theorem sign_one : sign (1 : F) = -1 := by simp [sign]

theorem chi_add (s : Finset ι) (z w : ι → F) : chi s (z + w) = chi s z * chi s w := by
  simp only [chi, Pi.add_apply, sign_add, prod_mul_distrib]

theorem chi_mul_self (s : Finset ι) (z : ι → F) : chi s z * chi s z = 1 := by
  rw [chi, ← prod_mul_distrib]
  exact prod_eq_one fun j _ => sign_mul_self _

theorem chi_sq (s : Finset ι) (z : ι → F) : chi s z ^ 2 = 1 := by
  rw [sq, chi_mul_self]

theorem abs_chi (s : Finset ι) (z : ι → F) : |chi s z| = 1 := by
  rw [chi, abs_prod]; exact prod_eq_one fun j _ => abs_sign _

theorem chi_zero (s : Finset ι) : chi s (0 : ι → F) = 1 := by
  simp [chi, sign_zero]

theorem chi_univ_mul_compl [Fintype ι] (s : Finset ι) (z : ι → F) :
    chi univ z * chi (univ \ s) z = chi s z := by
  have h : chi univ z = chi s z * chi (univ \ s) z := by
    rw [chi, chi, chi, ← prod_union disjoint_sdiff, union_sdiff_of_subset (subset_univ s)]
  rw [h, mul_assoc, chi_mul_self, mul_one]

theorem card_cube [Fintype ι] : Fintype.card (ι → F) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]

/-- Parities are orthogonal: `Σ_z χ_s χ_{s'} = 2^b [s = s']`. -/
theorem sum_chi_mul [Fintype ι] (s s' : Finset ι) :
    ∑ z : ι → F, chi s z * chi s' z = if s = s' then (2:ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · subst h
    simp only [chi_mul_self, sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one]
    push_cast; ring
  obtain ⟨j, hj⟩ : ∃ j, (j ∈ s ∧ j ∉ s') ∨ (j ∈ s' ∧ j ∉ s) := by
    by_contra hall
    push Not at hall
    exact h (ext fun j => ⟨fun h1 => (hall j).1 h1, fun h2 => (hall j).2 h2⟩)
  let v : ι → F := Pi.single j 1
  have hv : ∀ r : Finset ι, chi r v = if j ∈ r then -1 else 1 := fun r => by
    unfold chi
    split_ifs with hr
    · rw [← mul_prod_erase r _ hr]
      simp only [v, Pi.single_eq_same, sign_one]
      rw [prod_eq_one fun k hk => by
        rw [Pi.single_eq_of_ne (ne_of_mem_erase hk), sign_zero], mul_one]
    · exact prod_eq_one fun k hk => by
        simp only [v]
        rw [Pi.single_eq_of_ne (by rintro rfl; exact hr hk), sign_zero]
  have hflip : ∀ z, chi s (z + v) * chi s' (z + v) = -(chi s z * chi s' z) := fun z => by
    rw [chi_add, chi_add, hv, hv]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have he := Fintype.sum_equiv (Equiv.addRight v) (fun z => chi s (z + v) * chi s' (z + v))
    (fun z => chi s z * chi s' z) (fun _ => rfl)
  simp only [hflip, sum_neg_distrib] at he
  linarith

/-- Completeness: `Σ_s χ_s(z) χ_s(w) = 2^b [z = w]`. -/
theorem sum_chi_chi [Fintype ι] (z w : ι → F) :
    ∑ s : Finset ι, chi s z * chi s w = if z = w then (2:ℝ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ s : Finset ι, chi s z * chi s w = ∏ j ∈ s, sign (z j + w j) := fun s => by
    rw [← chi_add]; rfl
  simp_rw [h1]
  rw [← powerset_univ, ← prod_one_add]
  split_ifs with h
  · subst h
    simp [double_zero, sign_zero, card_univ]
    norm_num
  · obtain ⟨j, hj⟩ : ∃ j, z j ≠ w j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    refine prod_eq_zero (mem_univ j) ?_
    have : z j + w j = 1 := by
      rcases cases_bit (z j) with h0 | h0 <;> rcases cases_bit (w j) with h0' | h0' <;>
        simp_all
    rw [this, sign_one]; ring

/-- The Walsh coefficient `Ĝ(s) = 2^{-b} Σ_z G(z) χ_s(z)`. -/
def walsh [Fintype ι] (G : (ι → F) → ℝ) (s : Finset ι) : ℝ :=
  (∑ z, G z * chi s z) / 2 ^ Fintype.card ι

/-- Inversion: `G = Σ_s Ĝ(s) χ_s`. -/
theorem walsh_inversion [Fintype ι] (G : (ι → F) → ℝ) (z : ι → F) :
    ∑ s, walsh G s * chi s z = G z := by
  have h2 : (2:ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have h : ∀ s : Finset ι, walsh G s * chi s z =
      (∑ w, G w * (chi s w * chi s z)) / 2 ^ Fintype.card ι := fun s => by
    rw [walsh, div_mul_eq_mul_div, sum_mul]
    congr 1; exact sum_congr rfl fun w _ => by ring
  simp_rw [h, div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  simp_rw [← mul_sum, sum_chi_chi]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  field_simp

/-- Parseval for a combination of parities. -/
theorem parseval_sum [Fintype ι] (a : Finset ι → ℝ) :
    ∑ z : ι → F, (∑ s, a s * chi s z) ^ 2 = 2 ^ Fintype.card ι * ∑ s, a s ^ 2 := by
  have hexp : ∀ z : ι → F, (∑ s, a s * chi s z) ^ 2 =
      ∑ s, ∑ s', a s * a s' * (chi s z * chi s' z) := fun z => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by ring
  simp_rw [hexp]
  rw [sum_comm]
  rw [sum_congr rfl fun s _ => sum_comm]
  simp_rw [← mul_sum, sum_chi_mul]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [mul_sum]; exact sum_congr rfl fun s _ => by ring

/-- Parseval for the Walsh coefficients. -/
theorem walsh_parseval [Fintype ι] (G : (ι → F) → ℝ) :
    ∑ s, walsh G s ^ 2 = (∑ z, G z ^ 2) / 2 ^ Fintype.card ι := by
  have h := parseval_sum (walsh G)
  simp_rw [walsh_inversion] at h
  rw [h]; field_simp

/-- Cauchy–Schwarz for finite sums. -/
theorem abs_sum_mul_le {J : Type} [Fintype J] (a c : J → ℝ) :
    |∑ s, a s * c s| ≤ Real.sqrt (∑ s, a s ^ 2) * Real.sqrt (∑ s, c s ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)

end Leak.Vector
