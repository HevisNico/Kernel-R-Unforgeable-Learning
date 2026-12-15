module

public import M2Reduction

/-! Finite product laws and the counting estimate for the sparse compression matrix. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem iid [DecidableEq X] {K : Type} [RCLike K] (f : X → Y → K) :
    (𝔼 x : X → Y, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,Fintype.card_fun,
    Nat.cast_pow,Finset.prod_div_distrib,Finset.prod_const,Fintype.prod_sum]

theorem independent [DecidableEq X] [Nonempty Y] (s : Finset X) (p : Y → Prop) :
    prob (fun x : X → Y => ∀ i ∈ s, p (x i)) = prob p ^ s.card := by
  let f (i : X) (y : Y) := if i ∈ s → p y then (1:ℝ) else 0
  have v (x : X → Y) : (if ∀ i ∈ s, p (x i) then (1:ℝ) else 0) = ∏ i, f i (x i) := by
    split
    next h =>
      symm
      exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
    next h =>
      push Not at h
      obtain ⟨i,a,b⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,a,b])).symm
  have w (i : X) : (𝔼 y, f i y) = if i ∈ s then prob p else 1 := by
    by_cases h : i ∈ s <;> simp [f,h,Sampling.indicator]
  rw [Sampling.indicator]
  have g : (𝔼 x : X → Y, if ∀ i ∈ s, p (x i) then (1:ℝ) else 0) = ∏ i, 𝔼 y, f i y := by
    exact (Finset.expect_congr rfl fun x _ => v x).trans (iid f)
  refine Eq.trans (Eq.trans ?_ g) ?_
  · refine Finset.expect_congr rfl fun x _ => ?_
    by_cases h : ∀ i ∈ s, p (x i) <;> simp [h]
  simp_rw [w,← Finset.prod_filter]
  simp

theorem choose_le (n s : ℕ) {z : ℝ} (pos : 0 ≤ z) (le : (n:ℝ) ≤ s*z) :
    (n.choose s:ℝ) ≤ (3*z)^s := by
  have g : (s:ℝ)^s / s.factorial ≤ (3:ℝ)^s := by
    refine (Real.pow_div_factorial_le_exp _ (by positivity) s).trans ?_
    rw [← mul_one (s:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  refine (Nat.choose_le_pow_div s n).trans ?_
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) le _) (by positivity)).trans ?_
  rw [mul_pow,mul_comm ((s:ℝ)^s),mul_div_assoc,mul_pow,mul_comm ((3:ℝ)^s)]
  exact mul_le_mul_of_nonneg_left g (by positivity)

theorem sparse_count {n s : ℕ} (ps : 0 < s) (h : 1024*s ≤ n) :
    ((4*n).choose s:ℝ)*n.choose (4*s)*((4*s:ℝ)/n)^(s*8) ≤ (1/4:ℝ)^s := by
  have pn : 0 < n := by omega
  have a : ((4*n:ℕ):ℝ) ≤ s*(4*n/s:ℝ) := by push_cast; field_simp; exact le_rfl
  have b : (n:ℝ) ≤ ↑(4*s:ℕ)*((n:ℝ)/s) := by push_cast; field_simp; linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (choose_le _ _ (by positivity) a)
    (choose_le _ _ (by positivity) b) (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [pow_mul,mul_comm s 8,pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have e : (s:ℝ)/n ≤ 1/1024 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast h
  calc
    _ = 63700992*((s:ℝ)/n)^3 := by field_simp; ring
    _ ≤ 63700992*(1/1024:ℝ)^3 := by gcongr
    _ ≤ _ := by norm_num

end ProbeBounds.Time.Deletion
