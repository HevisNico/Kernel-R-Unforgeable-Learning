module

public import ArithWeilCount

/-! Twice the square root scale leaves more quadratic columns than constraints. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


variable {q t m : ℕ}

theorem room (ht : 32*(m+1) ≤ t) (hq : t^2 ≤ q) :
    2*t ≤ q ∧
    2*t*(q/2+(t+32*(m+1))+2*t*m+1) < 2*((t+32*(m+1))*(q/2)) := by
  have he : 2*t ≤ q := by nlinarith
  refine ⟨he,?_⟩
  have hh : t+32*(m+1)+2*t*m+1 ≤ 5*t*(m+1) := by nlinarith
  have h := Nat.mul_le_mul_left (2*t) hh
  have hu := Nat.mul_le_mul_right (m+1) (show t^2 ≤ 3*(q/2) by omega)
  have hl : 0 < (q/2)*(m+1) := Nat.mul_pos (by omega) (by omega)
  nlinarith only [h,hu,hl]

end Arithmetic.Weil
