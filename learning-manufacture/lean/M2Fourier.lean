module

public import M2Phase

/-! Center the success bound at its exact cycle average and remove the constant Fourier mode. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

open scoped ProbeBounds.Sampling
variable {e n p S T : ℕ} [NeZero p] {Q J A : Type} {δ : ℝ} {f : Vec n → Trit}

def baseline (p : ℕ) : ℝ := 1/2 + 1/(2*(p:ℝ))
def centered (j y : ZMod p) := payoff j y - baseline p

theorem centered_norm (j y : ZMod p) : ‖(centered j y : ℂ)‖ ≤ 1 := by
  have pp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have b : 1/(2*(p:ℝ)) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have a : (0:ℝ) ≤ 1/(2*p) := by positivity
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  unfold centered payoff baseline active
  split <;> push_cast <;> constructor <;> linarith

variable (idx : Vec e ≃ ZMod p)

def coeff (L : Dual e) (j : ZMod p) : ℂ :=
  ∑ y, (centered j (idx y) : ℂ) * phase (L (-y))

theorem coeff_zero (odd : p % 2 = 1) (j : ZMod p) : coeff idx 0 j = 0 := by
  have a : (𝔼 y, centered j y) = 0 := by
    rw [show (fun y => centered j y) = (fun y => payoff j y - baseline p) from rfl,
      Finset.expect_sub_distrib,Fintype.expect_const,balance odd,baseline,sub_self]
  rw [Finset.expect_eq_sum_div_card,div_eq_zero_iff] at a
  have h := a.resolve_right (by positivity)
  have u := Equiv.sum_comp idx (centered j)
  simp only [coeff,LinearMap.zero_apply,AddChar.map_zero_eq_one,mul_one,← Complex.ofReal_sum]
  rw [u,h,Complex.ofReal_zero]

theorem coeff_norm (L : Dual e) (j : ZMod p) : ‖coeff idx L j‖ ≤ (p:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have v := Finset.sum_le_sum (s := Finset.univ) fun y =>
    fun _ => (show ‖(centered j (idx y) : ℂ) * phase (L (-y))‖ ≤ 1 by
      rw [norm_mul,phase.norm_apply,mul_one]; exact centered_norm _ _)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_congr idx,ZMod.card,
    nsmul_eq_mul,mul_one] using v

omit [NeZero p] in
theorem inversion (j : ZMod p) (z : Vec e) :
    (centered j (idx z) : ℂ) = 𝔼 L : Dual e, coeff idx L j * phase (L z) := by
  simp only [coeff,Finset.sum_mul,mul_assoc,← AddChar.map_add_eq_mul,← map_add]
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect,Sampling.orthogonal faithful]
  simp [neg_add_eq_zero]

theorem payoff_bound [Fintype Q] (odd : p % 2 = 1) (pd : 0 ≤ δ)
    {view : Data e n → J → A} (loc : Local view) (hard : Hard f S T δ)
    (P : Program J A Q) (hw : Fintype.card Q ≤ 2^S) (ans : Q → ZMod p) :
    (𝔼 x, payoff (ans (P.state (view x) T)) (idx (outputs f x))) ≤ baseline p + p*δ := by
  let j := fun x => ans (P.state (view x) T)
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have v : ‖𝔼 x, (centered (j x) (idx (outputs f x)) : ℂ)‖ ≤ p*δ := by
    simp_rw [inversion idx]
    apply swap_bound
    intro L
    by_cases h : L = 0
    · simp [h,coeff_zero idx odd,mul_nonneg pp.le pd]
    have b := frequency_bound loc hard P hw (fun q => coeff idx L (ans q) / (p:ℂ))
      (fun q => by
        rw [norm_div,Complex.norm_natCast,div_le_one pp]
        exact coeff_norm _ _ _) h
    simp_rw [div_mul_eq_mul_div,div_eq_mul_inv] at b
    rw [← Finset.expect_mul,norm_mul,norm_inv,Complex.norm_natCast,← div_eq_mul_inv,
      div_le_iff₀ pp,mul_comm δ] at b
    exact b
  rw [← cast_avg,Complex.norm_real,Real.norm_eq_abs] at v
  unfold centered at v
  rw [Finset.expect_sub_distrib,Fintype.expect_const] at v
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans v)

end ProbeBounds.Time.Deletion
