module

public import SharpCost
public import TimeInput

/-! Binary success under uniform inputs and arbitrary independent finite tape laws.
Both seed words may be used for free in every transition and at output. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Sharp
open Binary Quartic
open scoped BigOperators Classical

variable {N c C D S T K H : ℕ} {Q Ω : Type} [Fintype Q] [NeZero H]

theorem fixed_tape (P : Strategy N c Q) (hc : 4 ≤ c) (enough : 2*c ≤ N)
    (pc : 0 < C) (cd : C ≤ D) (den : denominator (3*c) ≤ D) (hd : 8 ≤ D) (big : 1024*(K+5) ≤ D)
    (hh : H ≤ D) (lists : 2*H*C ≤ D) (miss : ratio K ^ H ≤ 1/C)
    (hs : 1 ≤ S) (hw : Fintype.card Q ≤ 2^S) (len : 2^((8*K+50)*D)*S ≤ N)
    (cap : T ≤ K*D*data N c) : P.success T ≤ 1/2 + 4 / C := by
  have dn := (data_length hc enough).2
  have sc := choose_scale hd big hs len dn
  have aux (s : Words N c) : 2 * P.hit T s - 1 ≤
      6 / (C:ℝ) + (if ¬controls N c s then (1:ℝ) else 0) := by
    by_cases h : controls N c s
    · simp only [h,not_true_eq_false,ite_false,add_zero]
      exact (advantage P s T).trans (deterministic (P.machine s) (P.label s)
        h sc den pc cd hh lists miss hw cap)
    rw [ite_eq_left h]
    have u : P.hit T s ≤ 1 := Finset.expect_le Finset.univ_nonempty fun _ _ => by
      split <;> norm_num
    linarith [show (0:ℝ) ≤ 6/C by positivity]
  have av := Finset.expect_le_expect (s := Finset.univ) fun s _ => aux s
  rw [Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const,
    Finset.expect_add_distrib,Fintype.expect_const] at av
  have cn : C ≤ N := cd.trans ((show D ≤ 2^((8*K+50)*D) from Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by rw [add_mul]; omega))).trans ((Nat.le_mul_of_pos_right _ hs).trans len))
  have error := (simultaneous_trees hc enough).trans (div_le_div_of_nonneg_left
    (by norm_num) (by positivity : 0 < (C:ℝ)) (by exact_mod_cast cn))
  unfold Strategy.success
  rw [Sampling.indicator] at error
  have err : (𝔼 s : Words N c, if ¬controls N c s then (1:ℝ) else 0) ≤ 2/C := by
    refine le_trans ?_ error
    refine Finset.expect_le_expect fun s _ => ?_
    by_cases h : controls N c s <;> simp [h]
  have t := av.trans (add_le_add_right err _)
  rw [show (6:ℝ)/C + 2/C = 2*(4/C) by ring] at t
  linarith

variable [Fintype Ω]

theorem randomized (μ : Law Ω) (P : Ω → Strategy N c Q) (hc : 4 ≤ c)
    (enough : 2*c ≤ N) (pc : 0 < C) (cd : C ≤ D) (den : denominator (3*c) ≤ D)
    (hd : 8 ≤ D) (big : 1024*(K+5) ≤ D)
    (hh : H ≤ D) (lists : 2*H*C ≤ D) (miss : ratio K ^ H ≤ 1/C) (hs : 1 ≤ S) (hw : Fintype.card Q ≤ 2^S)
    (len : 2^((8*K+50)*D)*S ≤ N) (cap : T ≤ K*D*data N c) :
    success μ P T ≤ 1/2 + 4 / C := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_left (fixed_tape (P w) hc enough pc cd den hd big hh lists miss hs hw len cap) (μ.pos w)
  rwa [← Finset.sum_mul,μ.total,one_mul] at t

theorem dyadic (hs : 1 ≤ S) (hd : 8*K+50 ≤ D) (big : 2^((8*K+50)*D)*S ≤ N) :
    ∃ d ≥ D, 2^((8*K+50)*d)*S ≤ N ∧ Real.logb 2 ((N:ℝ)/S) ≤ (8*K+51)*d := by
  let L := Nat.log 2 (N/S)
  let d := L/(8*K+50)
  have pow : 2^((8*K+50)*D) ≤ N/S := (Nat.le_div_iff_mul_le hs).mpr big
  have pos : 0 < N/S := lt_of_lt_of_le (by positivity) pow
  have np : 0 < N := lt_of_lt_of_le (by positivity) big
  have lo : (8*K+50)*D ≤ L := Nat.le_log_of_pow_le (by decide) pow
  have d0 : D ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact lo)
  have hi : L+1 ≤ (8*K+51)*d := by
    have e := Nat.lt_mul_of_div_lt (show L / (8*K+50) < d+1 from Nat.lt_succ_self _) (by omega)
    rw [add_mul,one_mul,mul_comm d] at e
    simp only [add_mul] at e ⊢
    omega
  refine ⟨d,d0,(Nat.le_div_iff_mul_le hs).mp ?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (8*K+50)*d ≤ L from Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self _ pos.ne')
  have upper := Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N/S)) hs
  have rat : (N:ℝ)/S ≤ (2:ℝ)^(L+1) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast upper.le
  refine (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) rat).trans ?_
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  exact_mod_cast hi

end ProbeBounds.Time.Sharp
