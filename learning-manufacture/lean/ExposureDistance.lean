module

public import ExposureTolerance

/-! Joint statistical distance for the complete transcript. The transcript
alphabet can encode the entire address and reply sequence. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I Y Z O : Type} {d : ℕ}

theorem Policy.label {v : Bits I → Z} (h : Policy I Z d v) (g : Z → O) :
    Policy I O d (fun x => g (v x)) := by
  induction h with
  | stop => exact .stop _ _
  | ask i _ _ _ _ ha hb =>
    simp only [apply_ite g]
    exact .ask i _ _ ha hb

variable [Fintype I] [DecidableEq I] [Fintype Y] [Fintype Z]

def discrepancy (v : Bits I → Z) (f : Bits I → Y) (z : Z) (y : Y) :=
  prob (fun x => v x = z ∧ f x = y) - prob (fun x => v x = z) / Fintype.card Y

def distance (v : Bits I → Z) (f : Bits I → Y) :=
  (∑ z, ∑ y, |discrepancy v f z y|) / 2

omit [Fintype Z] in
theorem discrepancy_eq (v : Bits I → Z) (f : Bits I → Y) (z : Z) (y : Y) :
    discrepancy v f z y = 𝔼 x, if v x = z then
      (if f x = y then (1:ℝ) else 0) - (Fintype.card Y:ℝ)⁻¹ else 0 := by
  unfold discrepancy prob
  rw [div_eq_mul_inv,expect_mul,← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  by_cases hv : v x = z <;> simp [hv,ind]

theorem test_discrepancy (v : Bits I → Z) (f : Bits I → Y) (b : Z → Y → Bool) :
    (∑ z, ∑ y, flag (b z y) * discrepancy v f z y) =
      𝔼 x, post (b (v x)) (f x) := by
  simp only [discrepancy_eq,Finset.mul_expect,sum_avg]
  apply expect_congr rfl
  intro x _
  have hx (z : Z) : (∑ y, flag (b z y) * (if v x = z then
      (if f x = y then (1:ℝ) else 0) - (Fintype.card Y:ℝ)⁻¹ else 0)) =
      if v x = z then post (b z) (f x) else 0 := by
    by_cases hz : v x = z
    · simp [hz,mul_sub,sum_sub_distrib,← sum_mul,post,expect_eq_sum_div_card,div_eq_mul_inv]
    simp [hz]
  simp_rw [hx]
  simp

theorem joint_distance {f : Bits I → Y} {ε : ℝ} (h : Transcript d f ε)
    {v : Bits I → Z} (hv : Policy I Z d v) : distance v f ≤ ε := by
  let w := discrepancy v f
  let b := fun z y => decide (0 ≤ w z y)
  let c := fun z y => !(b z y)
  have he (z y) : |w z y| = flag (b z y)*w z y - flag (c z y)*w z y := by
    by_cases hp : 0 ≤ w z y
    · simp [c,b,hp,flag,abs_of_nonneg hp]
    simp [c,b,hp,flag,abs_of_neg (lt_of_not_ge hp)]
  change (∑ z, ∑ y, |w z y|) / 2 ≤ ε
  simp only [he,sum_sub_distrib]
  unfold w
  rw [test_discrepancy,test_discrepancy]
  linarith [(abs_le.mp (h _ (hv.label b))).2,(abs_le.mp (h _ (hv.label c))).1]

end Exposure
