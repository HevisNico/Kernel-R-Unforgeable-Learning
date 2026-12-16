module

public import AndreevWeil
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.SplittingField.Construction

/-! # From quadratic level counts to discrepancy

Use the two nonzero levels and bound the number of zeros separately.
The integer estimate at floor(sqrt q) costs a factor of two, and
replacing m+1 by 2m costs another factor of two for positive degree.
-/

@[expose] public section
noncomputable section
namespace Andreev.Weil
open Polynomial Finset
open scoped Classical

/-- Convert the two multiplicity estimates into the squared discrepancy
bound, including the range where the trivial estimate already suffices. -/
theorem discrepancy {q m a b z : ℕ} (hm : 0 < m) (total : a+b+z = q) (zeros : z ≤ m)
    (pos : 32*(m+1) ≤ q.sqrt → a*(2*q.sqrt) ≤ q*(q.sqrt+32*(m+1)+m+1))
    (neg : 32*(m+1) ≤ q.sqrt → b*(2*q.sqrt) ≤ q*(q.sqrt+32*(m+1)+m+1)) :
    ((q - (2*b+z)) + ((2*b+z) - q))^2 ≤ (136*m)^2 * q := by
  let d := (q - (2*b+z)) + ((2*b+z) - q)
  change d^2 ≤ _
  by_cases large : 32*(m+1) ≤ q.sqrt
  · have cost := Nat.mul_le_mul zeros (Nat.sqrt_le_self q)
    have signs : d + q = 2*a + z ∨ d + q = 2*b + z := by unfold d; omega
    have est : d * q.sqrt ≤ q * (34*(m+1)) := by
      rcases signs with e | e
      · nlinarith only [pos large, cost, congrArg (· * q.sqrt) e, Nat.zero_le q]
      · nlinarith only [neg large, cost, congrArg (· * q.sqrt) e, Nat.zero_le q]
    have hq : q ≤ (2*q.sqrt)^2 :=
      (Nat.lt_succ_sqrt' q).le.trans (Nat.pow_le_pow_left (by omega) _)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < q.sqrt by omega) 2)
    calc
      _ = (d * q.sqrt)^2 := (mul_pow _ _ _).symm
      _ ≤ (q * (34*(m+1)))^2 := Nat.pow_le_pow_left est _
      _ = (34*(m+1))^2 * q * q := by ring
      _ ≤ (34*(m+1))^2 * q * (2*q.sqrt)^2 := Nat.mul_le_mul_left _ hq
      _ = (68*(m+1))^2 * q * q.sqrt^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  · have hq : q ≤ (136*m)^2 :=
      (Nat.lt_succ_sqrt' q).le.trans (Nat.pow_le_pow_left (by omega) _)
    have hd : d ≤ q := by unfold d; omega
    rw [sq]
    exact Nat.mul_le_mul (hd.trans hq) hd

variable {K : Type} [Field K] [Fintype K]

def fiber (f : K[X]) (c : ℤ) := univ.filter fun x => quadraticChar K (f.eval x) = c

theorem minus (f : K[X]) : fiber f (-1) = bad f := by
  ext x
  rw [fiber, bad, mem_filter, mem_filter, quadraticChar_neg_one_iff_not_isSquare,
    isSquare_iff_exists_sq]
  rfl

theorem partition (f : K[X]) :
    (fiber f 1).card + (bad f).card + (zeros f).card = Fintype.card K := by
  have point (x : K) :
      (if quadraticChar K (f.eval x) = 1 then 1 else 0) +
      (if ¬Sq (f.eval x) then 1 else 0) + (if f.eval x = 0 then 1 else 0) = (1 : ℕ) := by
    by_cases h : f.eval x = 0
    · simp [h, show Sq (0 : K) from ⟨0, by simp⟩]
    have iff : quadraticChar K (f.eval x) = 1 ↔ Sq (f.eval x) :=
      (quadraticChar_one_iff_isSquare h).trans (isSquare_iff_exists_sq _)
    by_cases sq : Sq (f.eval x)
    · rw [ite_eq_left (iff.mpr sq), ite_eq_right (not_not.mpr sq), ite_eq_right h]
    rw [ite_eq_right (mt iff.mp sq), ite_eq_left sq, ite_eq_right h]
  simpa only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ, smul_eq_mul, mul_one,
    fiber, bad, zeros] using sum_congr (s₁ := univ) rfl (fun x _ => point x)

/-- A squarefree nonconstant polynomial over a finite field has a
simple root in a finite extension. -/
theorem simple {f : K[X]} (sf : Squarefree f) (pos : 0 < f.natDegree) :
    ∃ a : f.SplittingField, (f.map (algebraMap K f.SplittingField)).eval a = 0 ∧
      (derivative (f.map (algebraMap K f.SplittingField))).eval a ≠ 0 := by
  obtain ⟨a, ha⟩ := (SplittingField.splits f).exists_eval_eq_zero
    (by rw [degree_map]; exact (natDegree_pos_iff_degree_pos.mp pos).ne')
  refine ⟨a, ha, ?_⟩
  rw [derivative_map, eval_map_algebraMap]
  rw [eval_map_algebraMap] at ha
  exact (PerfectField.separable_iff_squarefree.mpr sf).aeval_derivative_ne_zero ha

theorem of_levels
    (levels : ∀ (f : K[X]) (a : f.SplittingField),
      (f.map (algebraMap K f.SplittingField)).eval a = 0 →
      (derivative (f.map (algebraMap K f.SplittingField))).eval a ≠ 0 →
      32*(f.natDegree+1) ≤ (Fintype.card K).sqrt → ∀ c : ℤ, c ≠ 0 →
      (fiber f c).card*(2*(Fintype.card K).sqrt) ≤
        Fintype.card K * ((Fintype.card K).sqrt+32*(f.natDegree+1)+f.natDegree+1)) :
    WeilBound K := by
  intro f monic sf pos
  obtain ⟨a, ha, hu⟩ := simple sf pos
  refine discrepancy pos (partition f) (zeros_le monic.ne_zero) (fun h => ?_) (fun h => ?_)
  · exact levels f a ha hu h 1 one_ne_zero
  · rw [← minus]
    exact levels f a ha hu h (-1) (by decide)

end Andreev.Weil
