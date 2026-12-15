module

public import M2Deletion

/-! Uniform subcritical hardness of a ternary quartic satisfying the rank window. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {n k l S a T : ℕ}

def Ranks {F : Type} [Field F] (C : Tensor (Fin n) F) := ∀ j ∈ admissible n 3 (Binary.scale n), Strong C j

abbrev Good (C : Tensor (Fin n) Trit) := Ranks C

theorem at_size [NeZero n] {C : Tensor (Fin n) Trit} (good : Good C)
    (u : Small.Regime k l n a S) (den : denominator 3 ≤ k) :
    Strong C (16*Small.depth k l*Small.panel k l n) := by
  obtain ⟨hl,lo,hi⟩ := Finset.mem_filter.mp (u.rank (c := 1) den)
  apply good
  refine Finset.mem_filter.mpr ⟨hl,?_,hi⟩
  have lg := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (NeZero.ne n)).trans u.power)
  have d : 16 ≤ Small.depth k l := by unfold Small.depth; have := u.large; omega
  have h := Nat.mul_le_mul_right (Small.panel k l n) d
  have := u.pos
  unfold Binary.scale
  rw [mul_assoc 16]
  omega

theorem hardness (δ : ℝ) (pd : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n S T : ℕ} [NeZero n] {C : Tensor (Fin n) Trit},
      Good C → 1 ≤ S → R*S ≤ n → (T:ℝ) ≤ 1/18*n*Real.logb 2 ((n:ℝ)/S) →
      Hard (form C) S T δ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/δ)
  obtain ⟨R,hr,h⟩ := Small.growth (16+denominator 3+M)
    (by norm_num : (0:ℝ) < 1/18) (by norm_num) (by norm_num : (0:ℝ) < 1/2)
  refine ⟨R,hr,?_⟩
  intro n S T _ C good hs big cap Q _ P out χ hw unit ne
  let k := Small.passes (1/18) ((n:ℝ)/S)
  obtain ⟨lo,up⟩ := h ((n:ℝ)/S) ((le_div_iff₀ (by positivity)).mpr big)
  change 16+denominator 3+M ≤ k at lo
  rw [show (9:ℝ)*(1/18)+1/2 = 1 by norm_num,Real.rpow_one] at up
  have len : Small.divisor k*k^8*S ≤ n := by
    exact_mod_cast (le_div_iff₀ (by positivity : 0 < (S:ℝ))).mp up
  have u := Small.regime (by omega) hs len
  have time : T ≤ k*n := by
    have d : 1/18 * Real.logb 2 ((n:ℝ)/S) ≤ k := Nat.le_ceil _
    rw [mul_right_comm] at cap
    exact_mod_cast cap.trans (mul_le_mul_of_nonneg_right d (by positivity))
  apply (Small.fixed χ ne P out unit u (at_size good u (by omega)) hw time).trans
  rw [← one_div,div_le_iff₀ (by positivity)]
  have km : M ≤ n / Small.divisor k :=
    (show M ≤ k by omega).trans ((Nat.le_self_pow (by decide : 8 ≠ 0) k).trans u.exponent)
  have v : (M:ℝ) ≤ 2^(n / Small.divisor k+1) := by
    exact_mod_cast (km.trans (Nat.le_succ _)).trans Nat.lt_two_pow_self.le
  exact ((div_lt_iff₀ pd).mp hM).le.trans ((mul_le_mul_of_nonneg_right v pd.le).trans_eq
    (mul_comm _ _))

end ProbeBounds.Time.Deletion
