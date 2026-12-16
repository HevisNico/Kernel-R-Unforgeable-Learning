module

public import SixFifthsRestrict

/-! Theorem 1 of the six-fifths paper, unconditionally. `f_n` is bit `n-1`
of the product of two `n`-bit words (`OBDD.Computes (n-1)`), `π` ranges over
all orders of the `2n` input bits, `rows n (left π k) (right π k)` is the set
of residuals `R_π(k)` after the first `k` bits of `π`, and `internal D` is the
set of internal nodes of a diagram `D`. The residual lower bound
(`residualBound`) closes the interface `ResidualBound` of the top-level
assembly. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped Classical

/-- **Theorem 1.** There is an absolute constant `c > 0` such that for every
`n ≥ 1` and every order `π`, some cut `k ≤ 2n` has `R_π(k) ≥ c 2^{6n/5}`
distinct residuals. -/
theorem middle_bit_residuals_six_fifths :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 1 ≤ n → ∀ π : Order n, ∃ k ≤ 2*n,
      c * (2:ℝ)^((6*n:ℝ)/5) ≤ (rows n (left π k) (right π k)).card :=
  residual_bound_all residualBound

/-- **Theorem 1, lower bound for diagrams.** There is an absolute constant
`c > 0` such that for every `n ≥ 1`, every order `π` and every OBDD in the
order `π` computing bit `n-1` of the product, the diagram has at least
`c 2^{6n/5}` nodes. -/
theorem middle_bit_obdd_six_fifths :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 1 ≤ n → ∀ (π : Order n) (Node : Type) [Fintype Node]
      (D : OBDD π Node), D.Computes (n-1) → c * (2:ℝ)^((6*n:ℝ)/5) ≤ Fintype.card Node :=
  lower_bound_of_residuals residualBound

/-- **Theorem 1, lower bound for internal nodes.** The same for the number
`S_π` of internal nodes, for all large `n`. -/
theorem middle_bit_obdd_six_fifths_internal :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ (π : Order n) (Node : Type) [Fintype Node]
      (D : OBDD π Node), D.Computes (n-1) → c * (2:ℝ)^((6*n:ℝ)/5) ≤ (internal D).card :=
  lower_bound_internal residualBound

/-- **Theorem 1: `min_π S_π(n) = Θ(2^{6n/5})`.** For all large `n`, every
diagram in every order computing bit `n-1` of the product has at least
`c 2^{6n/5}` internal nodes, and some order (the ascending one) has a complete
diagram with at most `C 2^{6n/5}` nodes. -/
theorem middle_bit_obdd_theta :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      (∀ (π : Order n) (Node : Type) [Fintype Node] (D : OBDD π Node),
        D.Computes (n-1) → c * (2:ℝ)^((6*n:ℝ)/5) ≤ (internal D).card) ∧
      (∃ (π : Order n) (Node : Type) (_ : Fintype Node) (D : OBDD π Node),
        D.Computes (n-1) ∧ D.Levelled ∧ (Fintype.card Node : ℝ) ≤ C * (2:ℝ)^((6*n:ℝ)/5)) :=
  theta residualBound

/-- **Theorem 1, residual form.** The minimum over orders of the maximum
residual count is `Θ(2^{6n/5})`, for every `n ≥ 1`. -/
theorem middle_bit_residuals_theta :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n →
      (∀ π : Order n, ∃ k ≤ 2*n,
        c * (2:ℝ)^((6*n:ℝ)/5) ≤ (rows n (left π k) (right π k)).card) ∧
      (∃ π : Order n, ∀ k,
        ((rows n (left π k) (right π k)).card : ℝ) ≤ C * (2:ℝ)^((6*n:ℝ)/5)) :=
  theta_residuals residualBound

end SixFifths
