module

public import ProbeTranslate
public import ProbeBox

/-! Eliminate the first tree, keeping one common list of marks. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped BigOperators Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [AddCommGroup A] [One A]
  {m b d : ℕ} {R B : Tree I A}

def matrix (b : ℕ) (g : (I → A) → ℂ) (x : I → A) (i j : Panel I b) :=
  g (x + shift i j)

theorem local_fourth (br : R.bounded) (miss : R.misses m) (bm : b ≤ m)
    (g : (I → A) → ℂ) (x : I → A) :
    ‖𝔼 i : Panel I b, 𝔼 j, coeff R m i j x * g (x + shift i j)‖^4 ≤
    (mass (Fintype.card I) m b)⁻¹ ^ 4 * box (matrix b g x) := by
  by_cases h : R.run x = 0
  · have nonneg : 0 ≤ box (matrix b g x) :=
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
    simpa [coeff,h] using mul_nonneg (show 0 ≤ (mass (Fintype.card I) m b)⁻¹ ^ 4 by
      positivity) nonneg
  let S := trim m (R.unread x)
  have size : S.card = m := trim_card (miss x h)
  have t := weighted_box (matrix b g x) (panelWeight S) (panelWeight S)
  rw [weight_square S (bm.trans_eq size.symm),size,← mul_assoc,← pow_add] at t
  change ‖𝔼 i : Panel I b, 𝔼 j, (R.run x * (panelWeight S i * panelWeight S j)) *
    matrix b g x i j‖^4 ≤ _
  simp_rw [mul_assoc (R.run x),← Finset.mul_expect]
  rw [norm_mul,mul_pow]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (br x))).trans t

abbrev Marks (I : Type) [Fintype I] (d : ℕ) := Fin d → ↥(Finset.univ : Finset I)

def leaf (B : Tree I A) (m : ℕ) (f : (I → A) → ℂ) (W : Marks I d) :=
  marked (fun x => trim m (B.unread x)) (fun x => B.run x * f x) W

variable [Fintype A] [Nonempty I]

omit [AddCommGroup A] [One A] [Fintype A] [Nonempty I] in
theorem leaf_mean (miss : B.misses m) (f : (I → A) → ℂ) (x : I → A) :
    (𝔼 W : Marks I d, leaf B m f W x) =
      (↑(((m:ℝ)/Fintype.card I)^d) : ℂ) * (B.run x * f x) := by
  unfold leaf marked
  rw [gate,marks (Finset.subset_univ _)]
  by_cases h : B.run x = 0
  · simp [h]
  rw [density,trim_card (miss x h),Finset.card_univ]

theorem first_fourth (br : R.bounded) (mr : R.misses m) (mb : B.misses m)
    (bm : b ≤ m) (f : (I → A) → ℂ) (d : ℕ) :
    (((m:ℝ)/Fintype.card I)^d) ^ 4 * ‖𝔼 x, R.run x * (B.run x * f x)‖^4 ≤
    (mass (Fintype.card I) m b)⁻¹ ^ 4 *
    (𝔼 W : Marks I d, 𝔼 x, box (matrix b (leaf B m f W) x)) := by
  let r := ((m:ℝ)/Fintype.card I)^d
  have eq : (𝔼 W : Marks I d, 𝔼 x, R.run x * leaf B m f W x) =
      (r : ℂ) * (𝔼 x, R.run x * (B.run x * f x)) := by
    rw [Finset.expect_comm, Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Finset.mul_expect,leaf_mean mb,mul_left_comm]
  have : Nonempty ↥(Finset.univ : Finset I) := Finset.univ_nonempty.to_subtype
  have t := fourth (fun W : Marks I d => 𝔼 x, R.run x * leaf B m f W x)
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ r by unfold r; positivity),mul_pow] at t
  refine t.trans ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun W _ => ?_
  rw [double_translation mr bm,Finset.mul_expect]
  exact (fourth _).trans (Finset.expect_le_expect fun x _ => local_fourth br mr bm _ x)

end ProbeBounds.Quartic
