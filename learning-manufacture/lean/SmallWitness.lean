module

public import SmallCorrelation

/-! A short auxiliary list certifies existence of a colouring on every path. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

variable {k n m B l : ℕ}

theorem auxiliary (k : ℕ) : Sharp.ratio k ^ (8*(k+2)) ≤ 1/(8:ℝ) := by
  let z := -1/((k:ℝ)+2)
  have e : Sharp.ratio k ≤ Real.exp z := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp z)
    unfold z Sharp.ratio
    field_simp
    ring
  refine (pow_le_pow_left₀ (by unfold Sharp.ratio; positivity) e _).trans ?_
  rw [← Real.exp_nat_mul,show (↑(8*(k+2)) : ℝ)*z = -8 by
    unfold z; push_cast; field_simp,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 8])

theorem collisions (hk : 16 ≤ k) :
    (8*(k+2))^2*8*(k+2)^2 ≤ k^8 := by
  have a : (k+2)^4 ≤ (2*k)^4 := Nat.pow_le_pow_left (by omega) _
  have g : 8192 ≤ k^4 := le_trans (by decide : 8192 ≤ 16^4) (Nat.pow_le_pow_left hk _)
  calc
    _ = 512*(k+2)^4 := by ring
    _ ≤ 512*(2*k)^4 := Nat.mul_le_mul_left _ a
    _ = 8192*k^4 := by ring
    _ ≤ k^4*k^4 := Nat.mul_le_mul_right _ g
    _ = k^8 := by ring

theorem cheap (hk : 16 ≤ k) (pn : 0 < n) (hl : 5 ≤ l) (kl : k ≤ 2^l)
    (time : k^8*B ≤ (k+1)*n) (small : 2^(k+7*l)*m ≤ 2*n) :
    Sharp.penalty n (k^8) B (k+2) (4*m) (8*(k+2)) < 1 := by
  have a : (↑(k^8):ℝ)*(B/(n:ℝ)) ≤ ↑(k+1) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast time
  have u := Sharp.collision_bound (by decide : 0 < 8) (by positivity)
    (collisions hk) (a.trans (by exact_mod_cast (by omega : k+1 ≤ k+2)))
  have e : Sharp.missRate n (k^8) B (k+2) (8*(k+2)) ≤ 1/8 := by
    apply le_trans _ (auxiliary k)
    apply pow_le_pow_left₀ (by positivity)
    exact (div_le_div_of_nonneg_right a (by positivity)).trans_eq (by simp [Sharp.ratio])
  have fit : 8*(k+2)*(4*m*2^(k+2))*2*8 ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = 2^10*(k+2)*2^(k+2)*m := by ring
      _ ≤ 2^10*(2*2^l)*2^(k+2)*m := by gcongr; omega
      _ ≤ 2^(k+7*l)*m := by
        rw [← pow_succ',← pow_add,← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ _ := small
  have v : (↑(8*(k+2)):ℝ)*(↑(4*m)/(n:ℝ)*2^(k+2))*2 ≤ 1/8 := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast fit
  unfold Sharp.penalty Sharp.loss
  norm_num only [Nat.cast_ofNat] at u
  linarith

end ProbeBounds.Time.Small
