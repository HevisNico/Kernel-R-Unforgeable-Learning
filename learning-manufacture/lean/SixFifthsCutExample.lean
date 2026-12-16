module

public import SixFifthsCutMain
public import Mathlib.Tactic.IntervalCases

/-! The example of the last failed precision in the six-fifths paper:
`n = 20`, `G = 4`, `U = [3,10)`, `V = [11,18)` (reflected). Here `a = b = 7`,
`u = 3`, `w = 2`, the counts of (20) are `2` and `3`, `q = 2`, case R with
`D = R = 18`, `p₀ = 7`. The counting condition (24) fails at `p = 7` and holds
for `8 ≤ p ≤ P = 16`; at `p = 7` test L (code `X`) succeeds with `z = v = 11`. -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

theorem iOf_dec {G : ℕ} {U V : Finset ℕ} {p : ℕ} :
    iOf G U V p = if (xLow (5 * G) p (DOf V) U V).Nonempty then
      vOf G U V p - p - rOf G U V p else 0 := by
  unfold iOf FlagXAt; split_ifs <;> rfl

theorem jOf_dec {G : ℕ} {U V : Finset ℕ} {p : ℕ} :
    jOf G U V p = if (yHigh (5 * G) p (uOf G U) U V).Nonempty then
      tOf G U V p - (lOf G U V p + p) else 0 := by
  unfold jOf FlagYAt; split_ifs <;> rfl

namespace Example

/-- `U = [3,10)`. -/
abbrev U : Finset ℕ := Ico 3 10
/-- `V = [11,18)` in reflected coordinates. -/
abbrev V : Finset ℕ := Ico 11 18

theorem params : U.card = 7 ∧ V.card = 7 ∧ uOf 4 U = 3 ∧ wOf 4 V = 2 ∧ DOf V = 18 ∧
    ROf 4 V = 18 ∧ firstN 4 U V = 2 ∧ secondN 4 U V = 3 ∧ p0Of 4 U V = 7 ∧ POf 4 V = 16 := by
  decide

theorem choice : Choice20 4 U V := ⟨by decide, by decide, by decide, by decide⟩

theorem cut : Cut20 4 U V := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem overlap : uOf 4 U < DOf V := by decide

theorem fail7 : ¬CountAt 4 U V 7 := by
  unfold CountAt CountOK; rw [iOf_dec, jOf_dec]; decide

theorem counts (p : ℕ) (h8 : 8 ≤ p) (h16 : p ≤ 16) : CountAt 4 U V p := by
  unfold CountAt CountOK
  rw [iOf_dec, jOf_dec]
  interval_cases p <;> decide

/-- At `p = 7` test L succeeds with `z = v = 11` and `u = 3`. -/
theorem testL7 : TestL 20 4 7 11 3 U V := by unfold TestL; decide

theorem test7 : SomeTest (5 * 4) 4 7 U V :=
  Or.inl (Or.inr (Or.inr (Or.inr ⟨11, 3, testL7⟩)))

/-- At `p = 7` the cut is in case R with both flags, and code `X` of the row
`PXE` of Table 1 succeeds in the original orientation. -/
theorem table7 : TableTests 4 U V 7 := by
  have hR : wOf 4 V ≤ 2 * 4 := by decide
  have hfx : FlagXAt 4 U V 7 := by unfold FlagXAt; decide
  have hfy : FlagYAt 4 U V 7 := by unfold FlagYAt; decide
  have hv : vOf 4 U V 7 = 11 := by decide
  unfold TableTests
  rw [ite_eq_left hR, ite_eq_left hfx, ite_eq_left hfy]
  refine Or.inr (Or.inl (Or.inl ⟨hfx, ?_⟩))
  rw [hv, show uOf 4 U = 3 by decide]
  exact testL7

/-- The last failed precision is `k = 7 = p₀`, as `overlap_last` predicts. -/
theorem last : ¬CountAt 4 U V 7 ∧ (∀ p, 8 ≤ p → p ≤ POf 4 V → CountAt 4 U V p) ∧
    SomeTest (5 * 4) 4 7 U V :=
  ⟨fail7, fun p h8 h => counts p h8 (by rw [params.2.2.2.2.2.2.2.2.2] at h; exact h), test7⟩

end Example

end SixFifths.Cut
