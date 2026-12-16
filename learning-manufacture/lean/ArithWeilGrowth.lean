module

public import ArithWeilIsolate

/-! Uniform square-root cancellation over all finite extensions
implies the sharp coefficient bound over the base field. The initial
multiplicative constant disappears when taking high powers. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


variable {I : Type} [Fintype I] {a : I → ℂ} {R C : ℝ}

theorem growth (hR : 0 < R) (h : ∀ n : ℕ, ‖∑ i, a i ^ (n+1)‖ ≤ C*R^(n+1))
    (i : I) : ‖a i‖ ≤ R := by
  obtain ⟨B,hB⟩ := isolated h i
  by_contra! hh
  have ht : 1 < ‖a i‖/R := (one_lt_div hR).mpr hh
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B ht
  have he := hn.trans_le (pow_le_pow_right₀ ht.le (Nat.le_succ n))
  rw [div_pow,lt_div_iff₀ (by positivity)] at he
  exact he.not_ge (hB n)

theorem sharp {A S : ℕ → ℂ} {D : ℕ} (h₀ : A 0 = 1) (hD : ∀ i, D < i → A i = 0)
    (h : Recurrence A S) (hR : 0 < R)
    (hs : ∀ n : ℕ, ‖S (n+1)‖ ≤ C*R^(n+1)) :
    ‖S 1‖ ≤ D*R := by
  obtain ⟨J,f,a,ha,he⟩ := power_sums h₀ hD h
  have hu (n : ℕ) : ‖∑ i, a i ^ (n+1)‖ ≤ C*R^(n+1) := by
    simpa only [he,norm_neg] using hs n
  rw [he 0,norm_neg]
  simp only [Nat.zero_add,pow_one]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => growth hR hu i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hR.le

end Arithmetic.Weil
