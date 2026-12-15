module

public import TimeBox
public import SharpAverage
public import QuarticEvaluator

/-! Explicit powers of two for the finite two-tree estimate. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Sharp
open scoped BigOperators
open Binary Quartic
variable {n m b D t : ℕ}

theorem overhead (hm : 2*b ≤ m) (mp : 0 < m)
    (rate : n ≤ 2^(D)*m) :
    ((m.choose b:ℝ) / n.choose b)⁻¹ ^ 4 * ((m:ℝ)/n)⁻¹ ^ (4*b) ≤
      (2:ℝ)^((8*D+4)*b) := by
  have u := ratio_choose (b := b) (m := m) (n := n) (2^(D+1)) (by
    rw [pow_succ,mul_assoc]
    exact rate.trans (Nat.mul_le_mul_left _ (by omega)))
  have a : ((m.choose b:ℝ) / n.choose b)⁻¹ ≤ ((2:ℝ)^(D+1))^b := by
    rw [inv_div,div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : b ≤ m))]
    exact_mod_cast u
  have z : ((m:ℝ)/n)⁻¹ ≤ (2:ℝ)^(D) := by
    rw [inv_div,div_le_iff₀ (by positivity)]
    exact_mod_cast rate
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) a 4)
    (pow_le_pow_left₀ (by positivity) z (4*b)) (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  exact le_of_eq (by ring)

theorem inside (hd : 2 ≤ D) (ht : 1 ≤ t) (fit : 128*D+4 ≤ 2^t) (hb : 0 < b) (space : 2^((8*D+12)+t)*b ≤ n) :
    3 / (n.choose b:ℝ) + ((↑(8*(16*D*b)+4*b) : ℝ)/n)^b + ((2:ℝ)^(16*D*b))⁻¹ ≤
      5 / (2:ℝ)^((8*D+12)*b) := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) space
  have a : 2^((8*D+12))*b ≤ n+1-b := by
    have e := (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : (8*D+12)+1 ≤ (8*D+12)+t))).trans space
    rw [pow_succ,mul_right_comm] at e
    have := Nat.le_mul_of_pos_left b (by positivity : 0 < 2^((8*D+12)))
    omega
  have c : (2:ℝ)^((8*D+12)*b) ≤ n.choose b := by
    rw [pow_mul]
    exact_mod_cast many _ a
  have v : 8*(16*D*b)+4*b ≤ 2^(t)*b := by
    rw [show 8*(16*D*b)+4*b = (128*D+4)*b by ring]
    exact Nat.mul_le_mul_right _ fit
  have w : (↑(8*(16*D*b)+4*b) : ℝ)/n ≤ ((2:ℝ)^((8*D+12)))⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have g := Nat.mul_le_mul_left (2^((8*D+12))) v
    rw [← mul_assoc (2^((8*D+12))) (2^(t)),← pow_add,mul_comm _ (8*_+_)] at g
    exact_mod_cast g.trans space
  have last : ((2:ℝ)^(16*D*b))⁻¹ ≤ ((2:ℝ)^((8*D+12)*b))⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
  have t := pow_le_pow_left₀ (by positivity) w b
  rw [inv_pow,← pow_mul] at t
  refine (add_le_add (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) c)
    t) last).trans ?_
  simp only [div_eq_mul_inv]
  linarith

theorem combine (hb : 0 < b) :
    (2:ℝ)^((8*D+4)*b) * (5 / 2^((8*D+12)*b)) ≤ (((2:ℝ)^b)⁻¹)^4 := by
  rw [inv_pow,← pow_mul,← one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  have e : (8*D+4)*b + 3 + b*4 ≤ (8*D+12)*b := by
    simp only [add_mul]
    omega
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by norm_num : (5:ℝ) ≤ 2^3) (by positivity)) (by positivity)) ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) e

theorem box_small {N c : ℕ} {s : Seed Bit (width (index N c))}
    (ctl : controls N c s) (size : 16*D*b ∈ sizes N c)
    (ht : 1 ≤ t) (fit : 128*D+4 ≤ 2^t) (hd : 2 ≤ D) (hb : 0 < b) (hm : 2*b ≤ m) (mn : m ≤ data N c)
    (rate : data N c ≤ 2^(D)*m) (space : 2^((8*D+12)+t)*b ≤ data N c) :
    productBound (fun x => character (evaluate N c x s)) m (((2:ℝ)^b)⁻¹) := by
  intro R B br mr bb mb
  have dbl := Nat.mul_le_mul_right b (show 2 ≤ 4*(16*D) by omega)
  rw [mul_assoc 4] at dbl
  have h := ctl _ size R B b m b br mr bb mb (by omega) mn (by omega) dbl
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  exact h.trans ((mul_le_mul (overhead hm (by omega) rate)
    (inside hd ht fit hb space) (by positivity) (by positivity)).trans (combine hb))

end ProbeBounds.Time.Sharp
