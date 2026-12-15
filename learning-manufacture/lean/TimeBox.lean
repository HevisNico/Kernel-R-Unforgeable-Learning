module

public import TimeAverage
public import QuarticEvaluator

/-! Explicit powers of two for the finite two-tree estimate. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open scoped BigOperators
open Binary Quartic
variable {n m b D : ℕ}

theorem ratio_choose (R : ℕ) (h : n ≤ R*(m+1-b)) :
    n.choose b ≤ R^b * m.choose b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos b)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left h b).trans ?_)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)

theorem many (R : ℕ) (h : R*b ≤ n+1-b) : R^b ≤ n.choose b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos b)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.factorial_le_pow b)).trans (by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left h b).trans (Nat.pow_sub_le_descFactorial _ _))

theorem overhead (hd : 1 ≤ D) (hm : 2*b ≤ m) (mp : 0 < m)
    (rate : n ≤ 2^(3*D)*m) :
    ((m.choose b:ℝ) / n.choose b)⁻¹ ^ 4 * ((m:ℝ)/n)⁻¹ ^ (4*b) ≤
      (2:ℝ)^(28*D*b) := by
  have u := ratio_choose (b := b) (m := m) (n := n) (2^(3*D+1)) (by
    rw [pow_succ,mul_assoc]
    exact rate.trans (Nat.mul_le_mul_left _ (by omega)))
  have a : ((m.choose b:ℝ) / n.choose b)⁻¹ ≤ ((2:ℝ)^(3*D+1))^b := by
    rw [inv_div,div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : b ≤ m))]
    exact_mod_cast u
  have z : ((m:ℝ)/n)⁻¹ ≤ (2:ℝ)^(3*D) := by
    rw [inv_div,div_le_iff₀ (by positivity)]
    exact_mod_cast rate
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) a 4)
    (pow_le_pow_left₀ (by positivity) z (4*b)) (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  exact le_trans (le_of_eq (by ring :
    (3*D+1)*(b*4)+3*D*(4*b) = (24*D+4)*b)) (Nat.mul_le_mul_right _ (by omega))

theorem inside (hd : 1 ≤ D) (hb : 0 < b) (space : 2^(48*D)*b ≤ n) :
    3 / (n.choose b:ℝ) + ((↑(8*(32*D*b)+4*b) : ℝ)/n)^b + ((2:ℝ)^(32*D*b))⁻¹ ≤
      5 / (2:ℝ)^(32*D*b) := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) space
  have a : 2^(32*D)*b ≤ n+1-b := by
    have e := (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 32*D+1 ≤ 48*D))).trans space
    rw [pow_succ,mul_right_comm] at e
    have := Nat.le_mul_of_pos_left b (by positivity : 0 < 2^(32*D))
    omega
  have c : (2:ℝ)^(32*D*b) ≤ n.choose b := by
    rw [pow_mul]
    exact_mod_cast many _ a
  have v : 8*(32*D*b)+4*b ≤ 2^(16*D)*b := by
    have t : 260*D ≤ 2^(16*D) := by
      calc
        _ ≤ 2^9*2^D := Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le
        _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 8*(32*D*b)+4*b = (256*D+4)*b by ring]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) t)
  have w : (↑(8*(32*D*b)+4*b) : ℝ)/n ≤ ((2:ℝ)^(32*D))⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have g := Nat.mul_le_mul_left (2^(32*D)) v
    rw [← mul_assoc (2^(32*D)) (2^(16*D)),← pow_add,show 32*D+16*D = 48*D by omega,mul_comm _ (8*_+_)] at g
    exact_mod_cast g.trans space
  have t := pow_le_pow_left₀ (by positivity) w b
  rw [inv_pow,← pow_mul] at t
  refine (add_le_add (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) c)
    t) le_rfl).trans ?_
  simp only [div_eq_mul_inv]
  linarith

theorem combine (hd : 2 ≤ D) (hb : 0 < b) :
    (2:ℝ)^(28*D*b) * (5 / 2^(32*D*b)) ≤ (((2:ℝ)^b)⁻¹)^4 := by
  rw [inv_pow,← pow_mul,← one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  have e : 28*D*b + 3 + b*4 ≤ 32*D*b := by
    have := Nat.mul_le_mul_right b hd
    rw [show 28*D*b = 28*(D*b) by ring,show 32*D*b = 32*(D*b) by ring]
    omega
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by norm_num : (5:ℝ) ≤ 2^3) (by positivity)) (by positivity)) ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) e

theorem box_small {N c : ℕ} {s : Seed Bit (width (index N c))}
    (ctl : controls N c s) (size : 32*D*b ∈ sizes N c)
    (hd : 2 ≤ D) (hb : 0 < b) (hm : 2*b ≤ m) (mn : m ≤ data N c)
    (rate : data N c ≤ 2^(3*D)*m) (space : 2^(48*D)*b ≤ data N c) :
    productBound (fun x => character (evaluate N c x s)) m (((2:ℝ)^b)⁻¹) := by
  intro R B br mr bb mb
  have dbl := Nat.mul_le_mul_right b (show 2 ≤ 4*(32*D) by omega)
  rw [mul_assoc 4] at dbl
  have h := ctl _ size R B b m b br mr bb mb (by omega) mn (by omega) dbl
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  exact h.trans ((mul_le_mul (overhead (by omega) hm (by omega) rate)
    (inside (by omega) hb space) (by positivity) (by positivity)).trans (combine hd hb))

end ProbeBounds.Time
