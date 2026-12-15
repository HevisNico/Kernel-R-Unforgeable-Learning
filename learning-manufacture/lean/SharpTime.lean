module

public import SharpLimit

/-! The leading constant for bounded running time on the entire Boolean input. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open Binary Quartic

namespace Sharp
variable {N S T K H C c : ℕ}

theorem length_factor (hc : 4 ≤ c) (en : 2*c ≤ N) :
    (1-2/(c:ℝ))*N ≤ data N c := by
  have t := Nat.mul_le_of_le_div _ _ _ (largest hc en).1
  have a : (width (index N c):ℝ)*c ≤ N := by exact_mod_cast t
  have e : (N:ℝ) = data N c + 2*(width (index N c):ℝ) := by
    exact_mod_cast (data_length hc en).1
  have pc : 0 < (c:ℝ) := by exact_mod_cast (by omega : 0 < c)
  rw [sub_mul,one_mul,div_mul_eq_mul_div,sub_le_iff_le_add,← sub_le_iff_le_add',
    le_div_iff₀ pc]
  nlinarith [congrArg (fun x : ℝ => x*c) e]

theorem coefficient {η : ℝ} (he : 0 < η) (large : 51/η < K) :
    ((1-2/(c:ℝ))/8 - η) * (8*(K:ℝ)+51) ≤ K*(1-2/(c:ℝ)) := by
  have a := (div_lt_iff₀ he).mp large
  have b : (0:ℝ) ≤ 2/c := by positivity
  linarith

theorem lists (K : ℕ) (pc : 0 < C) : ∃ H : ℕ, 0 < H ∧ ratio K ^ H ≤ 1/C := by
  have a : ratio K < 1 := by unfold ratio; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨H,h⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/C by positivity) a
  refine ⟨H+1,by omega,?_⟩
  rw [pow_succ]
  exact (mul_le_of_le_one_right (by unfold ratio; positivity) a.le).trans h.le

def minimum (K c C H : ℕ) := 1024*(K+5)+denominator (3*c)+C+H+2*H*C

theorem finite_lower {Q Ω : Type} [Fintype Q] [Fintype Ω] [NeZero H]
    (μ : Law Ω) (P : Ω → Full.Machine N Q) (hc : 4 ≤ c) (pc : 0 < C)
    (miss : ratio K ^ H ≤ 1/C) (hs : 1 ≤ S) (hw : Fintype.card Q ≤ 2^S)
    (big : (2*c + 2^((8*K+50)*minimum K c C H))*S ≤ N)
    (good : 1/2 + 4/(C:ℝ) < Full.accuracy c μ P T) :
    (K:ℝ)*(1-2/(c:ℝ))*N*Real.logb 2 ((N:ℝ)/S) ≤ (8*(K:ℝ)+51)*T := by
  rw [add_mul] at big
  have en := (Nat.le_mul_of_pos_right (2*c) hs).trans ((Nat.le_add_right _ _).trans big)
  obtain ⟨d,hd,len,hi⟩ := dyadic hs (show 8*K+50 ≤ minimum K c C H by unfold minimum; omega)
    ((Nat.le_add_left _ _).trans big)
  unfold minimum at hd
  rw [Full.accuracy_eq hc en] at good
  have lower : K*d*data N c < T := by
    by_contra! h
    exact good.not_ge (randomized μ _ hc en pc (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) miss hs hw len h)
  have time : (K:ℝ)*d*data N c ≤ T := by exact_mod_cast lower.le
  have pos : 0 ≤ 1-2/(c:ℝ) := by
    have h : (4:ℝ) ≤ c := by exact_mod_cast hc
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  calc
    _ ≤ (K:ℝ)*(1-2/(c:ℝ))*N*((8*(K:ℝ)+51)*d) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = (8*(K:ℝ)+51)*(K*d*((1-2/(c:ℝ))*N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (length_factor hc en) (by positivity)).trans time) (by positivity)

end Sharp

/-- Uniform in the width cap, tape law and machine once N/S is large enough.
The slack η can be chosen independently of the fixed advantage ε. -/
theorem Full.leading_time_space (c : ℕ) (hc : 4 ≤ c) (ε η : ℝ) (he : 0 < ε) (hη : 0 < η) :
    ∃ R : ℕ, ∀ {N S T : ℕ} {Q Ω : Type} [Fintype Q] [Fintype Ω]
      (μ : Law Ω) (P : Ω → Full.Machine N Q), 1 ≤ S → Fintype.card Q ≤ 2^S →
      R*S ≤ N → 1/2 + ε ≤ Full.accuracy c μ P T →
      ((1-2/(c:ℝ))/8 - η) * N * Real.logb 2 ((N:ℝ)/S) ≤ T := by
  obtain ⟨C,h⟩ := exists_nat_gt (4/ε)
  have pc : 0 < C := by exact_mod_cast (lt_trans (by positivity : 0 < 4/ε) h)
  have gap : 4/(C:ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ he).mp h
  obtain ⟨K,hK⟩ := exists_nat_gt (51/η)
  obtain ⟨H,hH,miss⟩ := Sharp.lists K pc
  let _ : NeZero H := ⟨hH.ne'⟩
  refine ⟨2*c + 2^((8*K+50)*Sharp.minimum K c C H),?_⟩
  intro N S T Q Ω _ _ μ P hs hw big good
  have sn := (Nat.le_mul_of_pos_left S (by positivity)).trans big
  have lg := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show 1 ≤ (N:ℝ)/S by rw [le_div_iff₀ (by positivity),one_mul]; exact_mod_cast sn)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*K+51 by positivity)
  rw [← mul_assoc,← mul_assoc,mul_comm (8*(K:ℝ)+51)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Sharp.coefficient (c := c) hη hK) (by positivity)) lg).trans
    (Sharp.finite_lower μ P hc pc miss hs hw big ((add_lt_add_right gap _).trans_le good))

end ProbeBounds.Time
