module

public import ArithWeilTranslate

/-! Combining both signs and bounding the zero class yields cancellation at the multiplicity scale. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Exposure
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m t : ℕ}
variable {M : Type} [Field M] [Fintype M] [Algebra K M] {f : K[X]} {a : M}

theorem cancel (ho : ringChar K ≠ 2) (hf : f.natDegree ≤ m)
    (ha : (f.map (algebraMap K M)).eval a = 0)
    (hu : (derivative (f.map (algebraMap K M))).eval a ≠ 0)
    (ht : 32*(m+1) ≤ t) (ht' : t^2 ≤ Fintype.card K) :
    |∑ x, (quadraticChar K (f.eval x) : ℝ)| * (t:ℝ) ≤
      34*((m:ℝ)+1)*Fintype.card K := by
  have hn : f ≠ 0 := by intro h; simp [h] at hu
  have hz : ((level f 0).card:ℝ) ≤ m := by exact_mod_cast (zeros hn).trans hf
  have h (c : ℤ) (hc : c ≠ 0) :
      ((level f c).card:ℝ)*(2*t) ≤ Fintype.card K*((t:ℝ)+32*(m+1)+m+1) := by
    exact_mod_cast level_count ho hf ha hu ht ht' hc
  obtain ⟨he,hs⟩ := levels f
  have htp : (t:ℝ) ≤ Fintype.card K := by
    exact_mod_cast (show t ≤ Fintype.card K by nlinarith)
  rw [he,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t),← abs_mul,abs_le]
  have hh := congrArg (fun z : ℝ => z*t) hs
  have hb := (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) t)).trans
    (mul_le_mul_of_nonneg_left htp (Nat.cast_nonneg _))
  constructor <;> linarith only [h 1 one_ne_zero,h (-1) (by decide),hh,hb,
    (Nat.cast_nonneg (α := ℝ) (Fintype.card K))]

end Arithmetic.Weil
