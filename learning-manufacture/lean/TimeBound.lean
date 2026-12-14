module

public import TimeRandom
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A uniform logarithmic time-space lower bound under a bit cap.
The threshold and the implicit constant are independent of N, S and the program. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open Binary Quartic

variable {N S D C T c : ℕ}

theorem dyadic (hs : 1 ≤ S) (hd : 1 ≤ D) (big : 2^(96*D)*S ≤ N) :
    ∃ d ≥ D, 2^(96*d)*S ≤ N ∧ Real.logb 2 ((N:ℝ)/S) ≤ 192*d := by
  let L := Nat.log 2 (N/S)
  let d := L/96
  have pow : 2^(96*D) ≤ N/S := (Nat.le_div_iff_mul_le hs).mpr big
  have pos : 0 < N/S := lt_of_lt_of_le (by positivity) pow
  have np : 0 < N := lt_of_lt_of_le (by positivity) big
  have lo : 96*D ≤ L := Nat.le_log_of_pow_le (by decide) pow
  have d0 : D ≤ d := by unfold d; omega
  have hi : L+1 ≤ 192*d := by unfold d; omega
  refine ⟨d,d0,(Nat.le_div_iff_mul_le hs).mp ?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 96*d ≤ L by unfold d; omega)).trans (Nat.pow_log_le_self _ pos.ne')
  have upper := Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N/S)) hs
  have rat : (N:ℝ)/S ≤ (2:ℝ)^(L+1) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast upper.le
  refine (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) rat).trans ?_
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  exact_mod_cast hi

def threshold (c C : ℕ) := 2*c + 2^(96*(8+C+denominator (3*c)))

variable {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem finite_lower (μ : Law Ω) (P : Ω → Strategy N c Q)
    (hc : 4 ≤ c) (pc : 0 < C) (hs : 1 ≤ S) (hw : Fintype.card Q ≤ 2^S)
    (big : threshold c C * S ≤ N) (good : 1/2 + 4/(C:ℝ) < success μ P T) :
    (N:ℝ) * Real.logb 2 ((N:ℝ)/S) ≤ 768 * C * T := by
  unfold threshold at big
  rw [add_mul] at big
  have enough := (Nat.le_mul_of_pos_right (2*c) hs).trans ((Nat.le_add_right _ _).trans big)
  obtain ⟨d,hd,len,hi⟩ := dyadic hs (by omega : 1 ≤ 8+C+denominator (3*c))
    ((Nat.le_add_left _ _).trans big)
  have lower : d*N < 4*T*C := by
    by_contra! h
    exact good.not_ge (randomized μ P hc enough pc (by omega) (by omega) (by omega) hs hw len h)
  have t : (d:ℝ)*N ≤ 4*T*C := by exact_mod_cast lower.le
  calc
    _ ≤ (N:ℝ) * (192*d) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 192*((d:ℝ)*N) := by ring
    _ ≤ 192*(4*T*(C:ℝ)) := mul_le_mul_of_nonneg_left t (by norm_num)
    _ = _ := by ring

/-- For every fixed positive advantage, once N/S exceeds a fixed threshold,
the number of probes is at least a positive multiple of N log₂(N/S).
The threshold is uniform over all finite state spaces and tape laws. -/
theorem time_space (c : ℕ) (hc : 4 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ R : ℕ, ∀ {N S T : ℕ} {Q Ω : Type} [Fintype Q] [Fintype Ω]
      (μ : Law Ω) (P : Ω → Strategy N c Q), 1 ≤ S → Fintype.card Q ≤ 2^S →
      R*S ≤ N → 1/2 + ε ≤ success μ P T →
      a * N * Real.logb 2 ((N:ℝ)/S) ≤ T := by
  obtain ⟨C,h⟩ := exists_nat_gt (4/ε)
  have pc : 0 < C := by exact_mod_cast (lt_trans (by positivity : 0 < 4/ε) h)
  have gap : 4/(C:ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ he).mp h
  refine ⟨(768*C)⁻¹,by positivity,threshold c C,?_⟩
  intro N S T Q Ω _ _ μ P hs hw big good
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity)]
  exact finite_lower μ P hc pc hs hw big ((add_lt_add_right gap _).trans_le good)

end ProbeBounds.Time
