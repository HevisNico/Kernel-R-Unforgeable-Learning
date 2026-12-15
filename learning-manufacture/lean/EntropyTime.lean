module

public import EntropyLimit

/-! The leading coefficient with average conditional state entropy in place of width. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Sharp
open Binary Quartic
open scoped BigOperators Classical

open Full
variable {K t n r T N S c C H : ℕ}

theorem extra_block (pt : 1 ≤ t) (rn : r ≤ n) (large : K+2 ≤ r) (cap : T ≤ K*t*n) :
    ∃ B, 0 < B ∧ T+B ≤ r*B ∧ r*B ≤ (K+1+1)*t*n := by
  let B := (K+1)*t*n/r+1
  have pr : 0 < r := by omega
  have hi : B ≤ t*n := by
    have e : (K+1)*t*n < t*n*r := by
      rw [mul_assoc (K+1),mul_comm (t*n)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by have := pr.trans_le rn; positivity)
    exact (Nat.div_lt_iff_lt_mul pr).mpr e
  have lo : (K+1)*t*n ≤ r*B := by
    rw [mul_comm r B]
    exact (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) pr).le
  refine ⟨B,Nat.succ_pos _,?_,?_⟩
  · rw [add_mul,one_mul,add_mul] at lo
    omega
  unfold B
  rw [mul_add,mul_one,add_mul (K+1),one_mul,add_mul _ t]
  exact Nat.add_le_add (Nat.mul_div_le _ _) (rn.trans (Nat.le_mul_of_pos_left _ pt))

variable {Q Ω : Type} [Fintype Q] [Fintype Ω] [NeZero H]
theorem sufficient (μ : Law Ω) (P : Ω → Machine N Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (pc : 0 < C) (miss : ratio (K+1) ^ H ≤ 1/C)
    (hd : minimum (K+1) c C H ≤ t) (hs : 1 ≤ S)
    (len : 2^((8*(K+2)+50)*t)*S ≤ N) (pt : 0 < T)
    (cost : information μ P T ≤ ↑(2*S : ℕ)) (cap : T ≤ K*t*data N c) :
    accuracy c μ P T ≤ 1/2 + 5/C := by
  unfold minimum at hd
  have ht : 8 ≤ t := by omega
  have hz : 2^((8*(K+1)+50)*t)*(2^(8*t)*S) ≤ N := by
    rw [← mul_assoc,← pow_add,show (8*(K+1)+50)*t+8*t = (8*(K+2)+50)*t by ring]
    exact len
  have sc := choose_scale ht (by omega) (Nat.mul_pos (by positivity) hs) hz (data_length hc en).2
  have rn : blocks t ≤ data N c := by
    unfold blocks
    exact (Nat.pow_le_pow_right (by decide)
      (by rw [add_mul]; omega : 4*t ≤ (8*(K+1)+40)*t)).trans
      ((Nat.le_mul_of_pos_right _ sc.positive).trans sc.low)
  have kt : K+2 ≤ blocks t := by
    unfold blocks
    exact (show K+2 ≤ 4*t by omega).trans Nat.lt_two_pow_self.le
  obtain ⟨B,pb,room,time⟩ := extra_block (by omega) rn kt cap
  refine information_bound μ P hc en sc (by omega) pc (by omega) (by omega)
    (by omega) miss time pb room pt cost ?_
  have a : C ≤ 2^t := (show C ≤ t by omega).trans Nat.lt_two_pow_self.le
  rw [blocks,show 2^(4*t)*(2*S)*C = (2^(4*t)*2*C)*S by ring,← pow_succ]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_left _ a).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem real_budget (s : ℝ) (hs : 1 ≤ s) :
    1 ≤ ⌊s⌋₊ ∧ s ≤ ↑(2*⌊s⌋₊ : ℕ) := by
  have a : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by simpa using hs)
  have b : (1:ℝ) ≤ ⌊s⌋₊ := by exact_mod_cast a
  refine ⟨a,?_⟩
  push_cast
  linarith [Nat.lt_floor_add_one s]

theorem information_lower {s : ℝ} (μ : Law Ω) (P : Ω → Machine N Q)
    (hc : 4 ≤ c) (pc : 0 < C) (miss : ratio (K+1) ^ H ≤ 1/C)
    (hs : 1 ≤ s) (pt : 0 < T) (cost : information μ P T ≤ s)
    (big : (↑(2*c + 2^((8*(K+2)+50)*minimum (K+1) c C H) : ℕ) : ℝ)*s ≤ N)
    (good : 1/2 + 5/(C:ℝ) < accuracy c μ P T) :
    (K:ℝ)*(1-2/(c:ℝ))*N*Real.logb 2 ((N:ℝ)/s) ≤ (8*(K:ℝ)+67)*T := by
  obtain ⟨ps,up⟩ := real_budget s hs
  have nat : (2*c + 2^((8*(K+2)+50)*minimum (K+1) c C H))*⌊s⌋₊ ≤ N := by
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ s))
      (by positivity)).trans big
  rw [add_mul] at nat
  have en := (Nat.le_mul_of_pos_right (2*c) ps).trans ((Nat.le_add_right _ _).trans nat)
  obtain ⟨d,hd,len,hi⟩ := dyadic ps
    (show 8*(K+2)+50 ≤ minimum (K+1) c C H by unfold minimum; omega)
    ((Nat.le_add_left _ _).trans nat)
  have lower : K*d*data N c < T := by
    by_contra! h
    exact good.not_ge (sufficient μ P hc en pc miss hd ps len pt (cost.trans up) h)
  have time : (K:ℝ)*d*data N c ≤ T := by exact_mod_cast lower.le
  have pos : 0 ≤ 1-2/(c:ℝ) := by
    have h : (4:ℝ) ≤ c := by exact_mod_cast hc
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have pn : 0 < N := by omega
  have sp : 0 < s := by linarith
  have lg : Real.logb 2 ((N:ℝ)/s) ≤ (8*(K:ℝ)+67)*d := by
    refine (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.floor_le sp.le))).trans ?_
    push_cast at hi
    exact hi.trans_eq (by ring)
  calc
    _ ≤ (K:ℝ)*(1-2/(c:ℝ))*N*((8*(K:ℝ)+67)*d) :=
      mul_le_mul_of_nonneg_left lg (by positivity)
    _ = (8*(K:ℝ)+67)*(K*d*((1-2/(c:ℝ))*N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (length_factor hc en) (by positivity)).trans time) (by positivity)

end ProbeBounds.Time.Sharp

namespace ProbeBounds.Time.Full

/-- Average conditional entropy in bits suffices. There is no width assumption. -/
theorem information_time_space (c : ℕ) (hc : 4 ≤ c) (ε η : ℝ) (he : 0 < ε) (hη : 0 < η) :
    ∃ R : ℕ, ∀ {N T : ℕ} {S : ℝ} {Q Ω : Type} [Fintype Q] [Fintype Ω]
      (μ : Law Ω) (P : Ω → Machine N Q), 0 < T → 1 ≤ S → information μ P T ≤ S →
      (R:ℝ)*S ≤ N → 1/2 + ε ≤ accuracy c μ P T →
      ((1-2/(c:ℝ))/8 - η) * N * Real.logb 2 ((N:ℝ)/S) ≤ T := by
  obtain ⟨C,h⟩ := exists_nat_gt (5/ε)
  have pc : 0 < C := by exact_mod_cast (lt_trans (by positivity : 0 < 5/ε) h)
  have gap : 5/(C:ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ he).mp h
  obtain ⟨K,hK⟩ := exists_nat_gt (67/η)
  obtain ⟨H,hH,miss⟩ := Sharp.lists (K+1) pc
  let _ : NeZero H := ⟨hH.ne'⟩
  let R := 2*c + 2^((8*(K+2)+50)*Sharp.minimum (K+1) c C H)
  refine ⟨R,?_⟩
  intro N T S Q Ω _ _ μ P pt hs cost big good
  have hr : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from (show 1 ≤ 2*c by omega).trans (Nat.le_add_right _ _))
  have sn := (le_mul_of_one_le_left (by linarith : 0 ≤ S) hr).trans big
  have lg := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show 1 ≤ (N:ℝ)/S by rw [le_div_iff₀ (by linarith),one_mul]; exact sn)
  have coef : ((1-2/(c:ℝ))/8 - η) * (8*(K:ℝ)+67) ≤ K*(1-2/(c:ℝ)) := by
    have a := (div_lt_iff₀ hη).mp hK
    have b : (0:ℝ) ≤ 2/c := by positivity
    linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*K+67 by positivity)
  rw [← mul_assoc,← mul_assoc,mul_comm (8*(K:ℝ)+67)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right coef (by positivity)) lg).trans
    (Sharp.information_lower μ P hc pc miss hs pt cost big ((add_lt_add_right gap _).trans_le good))

end ProbeBounds.Time.Full
