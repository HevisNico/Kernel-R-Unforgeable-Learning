module

public import ArithWeilCancellation

/-! A uniform square-root bound for any finite-field polynomial having a simple root over an extension. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Exposure
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m t : ℕ}
variable {M : Type} [Field M] [Fintype M] [Algebra K M] {f : K[X]} {a : M}

theorem quadratic_rough (ho : ringChar K ≠ 2) (hf : f.natDegree ≤ m)
    (ha : (f.map (algebraMap K M)).eval a = 0)
    (hu : (derivative (f.map (algebraMap K M))).eval a ≠ 0) :
    ‖∑ x, (quadraticChar K (f.eval x) : ℂ)‖ ≤
      68*((m:ℝ)+1)*Real.sqrt (Fintype.card K) := by
  let q := Fintype.card K
  let t := q.sqrt
  let S := ∑ x, (quadraticChar K (f.eval x) : ℝ)
  have he : ‖∑ x, (quadraticChar K (f.eval x) : ℂ)‖ = |S| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    simp [S]
  rw [he]
  have hs : Real.sqrt q < (t:ℝ)+1 := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' q
  have hh : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (by positivity)
  by_cases ht : 32*(m+1) ≤ t
  · have hb := cancel ho hf ha hu ht (Nat.sqrt_le' q)
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < t by linarith)
    calc
      _ ≤ 34*((m:ℝ)+1)*q := hb
      _ = 34*((m:ℝ)+1)*Real.sqrt q*Real.sqrt q := by rw [mul_assoc _ (Real.sqrt q) (Real.sqrt q),hh]
      _ ≤ 34*((m:ℝ)+1)*Real.sqrt q*(2*t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 68*((m:ℝ)+1)*Real.sqrt q*t := by ring
  have hu' : (t:ℝ)+1 ≤ 32*((m:ℝ)+1) := by exact_mod_cast (show t+1 ≤ 32*(m+1) by omega)
  have hz : |S| ≤ (q:ℝ) := by
    obtain ⟨hl,hr⟩ := levels f
    unfold S q
    rw [hl,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (level f 1).card,
      Nat.cast_nonneg (α := ℝ) (level f (-1)).card,Nat.cast_nonneg (α := ℝ) (level f 0).card]
  exact hz.trans (hh.ge.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

end Arithmetic.Weil
