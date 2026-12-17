import IrrevBridgeGerber

/-! # Non-vacuity of the entropy curve and of (mgl)

* `curveF_quarter`: at `p = 1/4`, `F_{1,1}(1) = 1 - h(1/4) ∈ (0, 1)`; the curve is a genuine
  contraction of the deficit (`F_{1,1}(1) < 1`), not the trivial bound.
* `mgl_eq_pointBit`: for a deterministic bit (deficit `1`) and trivial side information, both
  sides of (mgl) equal `1 - h(p)`: the bound is attained, for every `0 ≤ p ≤ 1`.
* `mgl_pointBit_quarter`: the same at `p = 1/4`, with value `1 - h(1/4) > 0`.
* `gerberPhi_half_ge_quarter`: at `p = 1/4`, the chord bound `φ(1)/2 ≤ φ(1/2)` from concavity
  and `φ(0) = 0`.
-/

noncomputable section

namespace Irrev.Bridge

open Real Finset Irrev Irrev.Cap.Upper

theorem binEntBits_quarter_pos : 0 < binEntBits (1 / 4) :=
  div_pos (Real.binEntropy_pos (by norm_num) (by norm_num)) (Real.log_pos (by norm_num))

theorem binEntBits_quarter_lt_one : binEntBits (1 / 4) < 1 := binEntBits_lt_one (by norm_num)

theorem curveF_quarter :
    curveF (1 / 4) 1 1 1 = 1 - binEntBits (1 / 4) ∧ 0 < curveF (1 / 4) 1 1 1 ∧
      curveF (1 / 4) 1 1 1 < 1 := by
  have e : curveF (1 / 4) 1 1 1 = 1 - binEntBits (1 / 4) := by
    rw [curveF_sat one_pos le_rfl, ptime_one, one_mul]
  refine ⟨e, ?_, ?_⟩ <;> rw [e]
  · linarith [binEntBits_quarter_lt_one]
  · linarith [binEntBits_quarter_pos]

/-- A deterministic bit (`X = 1`) with trivial side information. -/
def pointBit : Unit → Config Unit → ℝ := fun _ x => if x () then 1 else 0

theorem pointBit_law : (∀ u x, 0 ≤ pointBit u x) ∧ ∑ u, ∑ x, pointBit u x = 1 := by
  refine ⟨fun u x => by unfold pointBit; split_ifs <;> norm_num, ?_⟩
  rw [Fintype.sum_unique, ← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm, Fintype.sum_bool]
  simp [pointBit]

theorem condEntBits_pointBit : condEntBits pointBit = 0 := by
  rw [← condEntBits_comp_equiv (Equiv.funUnique Unit Bool).symm, condEntBits_eq_cent,
    Fintype.sum_unique]
  unfold cent
  rw [Fintype.sum_bool]
  simp [pointBit]

theorem condEntBits_flipOut_pointBit (p : ℝ) :
    condEntBits (flipOut p pointBit) = binEntBits p := by
  rw [← condEntBits_comp_equiv (Equiv.funUnique Unit Bool).symm, condEntBits_eq_cent,
    Fintype.sum_unique]
  unfold cent
  have hx : ∀ y : Config Unit, flipOut p pointBit () y = flipProb p (xor true (y ())) := by
    intro y
    unfold flipOut
    rw [← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm, Fintype.sum_bool]
    simp [pointBit, flipLaw]
  simp only [hx]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [Equiv.funUnique_symm_apply]
  simp [flipProb, binEntBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]

/-- (mgl) is attained by a deterministic bit: both sides equal `1 - h(p)`. -/
theorem mgl_eq_pointBit {p : ℝ} :
    (Fintype.card Unit : ℝ) - condEntBits (flipOut p pointBit) = 1 - binEntBits p ∧
      curveF p (Fintype.card Unit) 1 ((Fintype.card Unit : ℝ) - condEntBits pointBit) =
        1 - binEntBits p := by
  rw [condEntBits_flipOut_pointBit, condEntBits_pointBit, Fintype.card_unit, Nat.cast_one,
    sub_zero, curveF_sat one_pos le_rfl, ptime_one, one_mul]
  exact ⟨rfl, rfl⟩

theorem mgl_pointBit_quarter :
    (Fintype.card Unit : ℝ) - condEntBits (flipOut (1 / 4) pointBit) =
      curveF (1 / 4) (Fintype.card Unit) 1 ((Fintype.card Unit : ℝ) - condEntBits pointBit) ∧
      0 < (Fintype.card Unit : ℝ) - condEntBits (flipOut (1 / 4) pointBit) := by
  obtain ⟨h1, h2⟩ := mgl_eq_pointBit (p := 1 / 4)
  refine ⟨h1.trans h2.symm, ?_⟩
  rw [h1]; linarith [binEntBits_quarter_lt_one]

/-- The hypotheses of (mgl) are satisfiable and its conclusion is an equality here. -/
example : (Fintype.card Unit : ℝ) - condEntBits (flipOut (1 / 4) pointBit) ≤
    curveF (1 / 4) (Fintype.card Unit) 1 ((Fintype.card Unit : ℝ) - condEntBits pointBit) :=
  mgl (by norm_num) (by norm_num) pointBit pointBit_law.1 pointBit_law.2

example : GerberBound (1 / 4) := gerberBound (by norm_num) (by norm_num)

/-- At `p = 1/4`: the chord bound `φ(1)/2 ≤ φ(1/2)` (concavity and `φ(0) = 0`). -/
theorem gerberPhi_half_ge_quarter :
    gerberPhi (1 / 4) 1 / 2 ≤ gerberPhi (1 / 4) (1 / 2) := by
  have h := le_gerberPhi_mul (q := 1 / 4) (l := 1 / 2) (d := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
  rw [mul_one] at h
  linarith

end Irrev.Bridge
