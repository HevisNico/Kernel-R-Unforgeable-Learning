module

public import M2Spread

/-! A sparse random matrix simultaneously amplifies all dense words. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

abbrev Rows (n d : ℕ) := Fin (4*n) → Draw (2*n) d
variable {n d : ℕ}

def amplify (g : Rows n d) : Vec (2*n) →ₗ[Trit] Vec (4*n) where
  toFun x j := row (g j) x
  map_add' x y := by ext; simp [row,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [row,Finset.mul_sum,mul_left_comm]

def Short (x : Vec (2*n)) (g : Rows n d) :=
  Dense x ∧ 1024*(support (amplify g x)).card < n

theorem short_bound [NeZero n] (gd : rate^d ≤ 1/24) (x : Vec (2*n)) :
    prob (Short (d := d) x) ≤ (1/2:ℝ)^(4*n) := by
  have hn := NeZero.pos n
  let f := fun r : Draw (2*n) d => if row r x ≠ 0 then (1/16:ℝ) else 1
  rw [Sampling.indicator]
  by_cases a : Dense x
  case neg => simp [Short,a]
  have u : (𝔼 r, f r) ≤ 7/16 := by
    have z := row_zero a gd
    rw [Sampling.indicator] at z
    refine le_trans (b := 𝔼 r : Draw (2*n) d, ((if row r x = 0 then (1:ℝ) else 0)+1/16))
      (Finset.expect_le_expect fun r _ => ?_) ?_
    · by_cases h : row r x = 0 <;> norm_num [f,h]
    rw [Finset.expect_add_distrib,Fintype.expect_const]
    have w : (𝔼 r : Draw (2*n) d, if row r x = 0 then (1:ℝ) else 0) ≤ 3/8 :=
      le_trans (Finset.expect_le_expect fun r _ => by by_cases h : row r x = 0 <;> simp [h]) z
    linarith
  refine le_trans (b := 𝔼 g : Rows n d, ((9/8:ℝ)^(4*n)*∏ i, f (g i)))
    (Finset.expect_le_expect fun g _ => ?_) ?_
  · have eq : (∏ i, f (g i)) = (1/16:ℝ)^(support (amplify g x)).card := by
      unfold f
      rw [← Finset.prod_filter,Finset.prod_const]
      rfl
    rw [eq,one_div,inv_pow,← div_eq_mul_inv]
    split
    next h =>
      rw [one_le_div (by positivity)]
      have := h.2
      refine (pow_le_pow_left₀ (by norm_num) (show (16:ℝ) ≤ (9/8)^32 by norm_num) _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    positivity
  rw [← Finset.mul_expect,iid (fun (_ : Fin (4*n)) r => f r),Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← mul_pow]
  have pf : 0 ≤ 𝔼 r, f r := Finset.expect_nonneg fun r _ => by unfold f; split <;> norm_num
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem rows_exist (n : ℕ) [NeZero n] (gd : rate^d ≤ 1/24) :
    ∃ g : Rows n d, ∀ x, Dense x → n ≤ 1024*(support (amplify g x)).card := by
  by_contra! h
  have c (g : Rows n d) (_ : True) : ∃ x, Short x g := h g
  have z := (Sampling.union_bound _ _ c).trans (Finset.sum_le_sum fun x _ => short_bound gd x)
  simp only [Sampling.indicator,ite_true,Fintype.expect_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Vec,Fintype.card_fun,Fintype.card_fin,
    show Fintype.card Trit = 3 from ZMod.card 3,Nat.cast_pow,Nat.cast_ofNat] at z
  rw [pow_mul,pow_mul (1/2:ℝ),← mul_pow] at z
  apply lt_irrefl (1:ℝ)
  refine lt_of_le_of_lt z ?_
  exact (pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne n))

end ProbeBounds.Time.Deletion
