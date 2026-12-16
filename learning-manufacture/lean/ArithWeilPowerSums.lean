module

public import ArithWeilDerivative

/-! A finite coefficient sequence satisfying the Newton recurrence
expresses each positive extension sum as a negative power sum. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open PowerSeries

def Recurrence (A S : ℕ → ℂ) :=
  ∀ n : ℕ, (n+1:ℂ)*A (n+1) = ∑ i ∈ range (n+1), S (i+1)*A (n-i)

theorem power_sums {A S : ℕ → ℂ} {D : ℕ} (h₀ : A 0 = 1) (hD : ∀ i, D < i → A i = 0)
    (h : Recurrence A S) :
    ∃ (I : Type) (_ : Fintype I) (a : I → ℂ), Fintype.card I ≤ D ∧
      ∀ n : ℕ, S (n+1) = -(∑ i, a i ^ (n+1)) := by
  let P := trunc (D+1) (mk A)
  have he (n) : P.coeff n = A n := by
    rw [show P = _ from rfl,coeff_trunc,coeff_mk]
    split
    · rfl
    exact (hD _ (by omega)).symm
  have hp : P.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero,he,h₀]
  obtain ⟨I,fi,a,ha,hf⟩ := linear_factors P hp
  have hd : derivative (P : PowerSeries ℂ) = mk (fun i => S (i+1)) * P := by
    apply PowerSeries.ext
    intro n
    rw [coeff_derivative,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa only [Polynomial.coeff_coe,coeff_mk,he,mul_comm] using h n
  have hg : (P : PowerSeries ℂ) = ∏ i, (1-C (a i)*X) := by
    rw [hf]
    change Polynomial.coeToPowerSeries.ringHom _ = _
    rw [map_prod]
    simp
  have hn : (P : PowerSeries ℂ) ≠ 0 := by
    intro hz
    have hc := congrArg (coeff 0) hz
    simp [he,h₀] at hc
  have hl := log_product a univ
  rw [← hg,hd] at hl
  have hs := mul_right_cancel₀ hn hl
  refine ⟨I,fi,a,ha.le.trans (Nat.le_of_lt_succ (natDegree_trunc_lt _ _)),fun n => ?_⟩
  have hu := congrArg (coeff n) hs
  simpa only [map_sum,series,coeff_mk,sum_neg_distrib] using hu

end Arithmetic.Weil
