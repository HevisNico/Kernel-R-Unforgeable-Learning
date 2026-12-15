module

public import QuarticPower
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds

/-! A finite parameter window for the powering construction. Logarithms
are specified by upper bounds on n and n/h in powers of the field size. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped BigOperators Classical

variable {p n h l k q L : ℕ}

theorem choose_budget (hp : 2 ≤ p) (cover : n ≤ h*p^l) :
    n.choose h ≤ p^((l+2)*h) := by
  have hn : (n:ℝ) ≤ h*(p:ℝ)^l := by exact_mod_cast cover
  have e : Real.exp 1 ≤ (p:ℝ)^2 := by
    refine Real.exp_one_lt_three.le.trans ?_
    exact_mod_cast (show 3 ≤ p^2 from (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hp _))
  have g : (h:ℝ)^h / h.factorial ≤ ((p:ℝ)^2)^h := by
    refine (Real.pow_div_factorial_le_exp _ (by positivity) h).trans ?_
    rw [← mul_one (h:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le e _
  have bound : (n.choose h:ℝ) ≤ (p:ℝ)^((l+2)*h) := by
    refine (Nat.choose_le_pow_div h n).trans ?_
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn _) (by positivity)).trans ?_
    rw [mul_pow,mul_comm ((h:ℝ)^h),mul_div_assoc,pow_mul,pow_add,mul_pow]
    exact mul_le_mul_of_nonneg_left g (by positivity)
  exact_mod_cast bound

def trials (l : ℕ) := 8*l+24

theorem bias_budget (hp : 2 ≤ p) (hn : n ≤ p^L) (len : 4*L + 4*k*trials l ≤ q) :
    errorRate n q p ≤ ((p:ℝ)^(4*k*trials l))⁻¹ := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [errorRate,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have c := Nat.pow_le_pow_left hn 4
  rw [← pow_mul,mul_comm L 4] at c
  exact_mod_cast (Nat.mul_le_mul_right (p^(4*k*trials l)) c).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) len : _ ≤ p^q)

theorem rate_budget (hp : 2 ≤ p) (hk : 0 < k) (cover : n ≤ 4*k*p^l) :
    failureRate n p k (trials l) ≤ ((p:ℝ)^(4*k))⁻¹ := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have four : 4 ≤ p^(4*k) := (by decide : 4 ≤ 2^2).trans
    ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have count := Nat.pow_le_pow_left (choose_budget hp cover) 4
  rw [failureRate,← one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have t := Nat.mul_le_mul_right (p^(4*k))
    (Nat.mul_le_mul (Nat.mul_le_mul_right (p^(2*(4*k))) count) four)
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,
    show (l+2)*(4*k)*4 + 2*(4*k) + 4*k + 4*k = 2*k*trials l by unfold trials; ring] at t
  exact_mod_cast t

/-- For each h = 4k choose l with n ≤ h p^l. The tests use 8l+24 columns.
The same pair of words is used at every size. -/
structure Window (n q p L : ℕ) (sizes : Finset ℕ) (levels : ℕ → ℕ) : Prop where
  positive : 0 < L
  length : n ≤ p^L
  lower : ∀ k ∈ sizes, 2*L ≤ 4*k
  upper : ∀ k ∈ sizes, 4*k ≤ n
  cover : ∀ k ∈ sizes, n ≤ 4*k*p^(levels k)
  columns : ∀ k ∈ sizes, trials (levels k) ≤ 2*k
  seed : ∀ k ∈ sizes, 4*L + 4*k*trials (levels k) ≤ q

variable {sizes : Finset ℕ} {levels : ℕ → ℕ}

theorem window_sum (hp : 2 ≤ p) (win : Window n q p L sizes levels) :
    (∑ k ∈ sizes, failureRate n p k (trials (levels k))) ≤ ((p:ℝ)^L)⁻¹ := by
  have one : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have pp : 0 < (p:ℝ) := lt_of_lt_of_le zero_lt_one one
  have lp := win.positive
  have sub : sizes ⊆ Finset.range n := by
    intro k hk
    have := win.lower k hk
    have := win.upper k hk
    exact Finset.mem_range.mpr (by omega)
  have card : (sizes.card:ℝ) ≤ (p:ℝ)^L := by
    exact_mod_cast (Finset.card_le_card sub).trans
      ((Finset.card_range n).le.trans win.length)
  calc
    _ ≤ ∑ _k ∈ sizes, ((p:ℝ)^(2*L))⁻¹ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have lo := win.lower k hk
      refine (rate_budget hp (by omega) (win.cover k hk)).trans ?_
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one lo)
    _ ≤ (p:ℝ)^L * ((p:ℝ)^(2*L))⁻¹ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by rw [mul_comm 2 L,pow_mul]; field_simp

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  (e : K ≃ₗ[F] (Fin q → F)) {χ : AddChar F ℂ}

theorem window_failure (hχ : χ ≠ 0) (win : Window n q (Fintype.card F) L sizes levels) :
    prob (fun s => ¬ ∀ k ∈ sizes, Strong (tensor e n s) k) ≤
      ((Fintype.card F:ℝ)^L)⁻¹ := by
  have hp : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact (simultaneous e hχ n sizes (fun k => trials (levels k)) win.upper win.columns
    (fun k hk => bias_budget hp win.length (win.seed k hk))).trans (window_sum hp win)

theorem window_strong (hχ : χ ≠ 0) (win : Window n q (Fintype.card F) L sizes levels) :
    ∃ s, ∀ k ∈ sizes, Strong (tensor e n s) k := by
  have hp : 2 ≤ Fintype.card F := Fintype.one_lt_card
  apply exists_strong e hχ n sizes (fun k => trials (levels k)) win.upper win.columns
    (fun k hk => bias_budget hp win.length (win.seed k hk))
  exact (window_sum hp win).trans_lt (inv_lt_one_of_one_lt₀
    (one_lt_pow₀ (by exact_mod_cast Fintype.one_lt_card (α := F)) win.positive.ne'))

end ProbeBounds.Quartic
