module

public import SharpScale

/-! Rounding the running time and paying for both lists of addresses. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Sharp
open Binary Quartic
open scoped BigOperators
variable {K H n N c t D S b C T r B m : ℕ}

def ratio (K : ℕ) : ℝ := ((K:ℝ)+1)/(K+2)

theorem round_blocks (pr : 0 < r) (rn : r ≤ n) (pt : 1 ≤ t)
    (cap : T ≤ K*t*n) : ∃ B, T ≤ r*B ∧ r*B ≤ (K+1)*t*n := by
  refine ⟨T/r+1,?_,?_⟩
  · rw [mul_comm]
    exact (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) pr).le
  rw [mul_add,mul_one,add_mul,one_mul,add_mul]
  exact Nat.add_le_add ((Nat.mul_div_le _ _).trans cap) (rn.trans (Nat.le_mul_of_pos_left _ pt))

theorem collision_bound (pc : 0 < C) (pr : 0 < r)
    (fit : H^2*C*D^2 ≤ r) (time : (r:ℝ)*(B/(n:ℝ)) ≤ D) :
    collision n r B H ≤ 1 / C := by
  let z := (B:ℝ)/n
  change (H:ℝ)*(H*(r*z*z)) ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < r by positivity)
  rw [one_mul]
  calc
    _ = (H:ℝ)^2*C*(r*z)^2 := by ring
    _ ≤ (H:ℝ)^2*C*D^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) time 2) (by positivity)
    _ ≤ _ := by exact_mod_cast fit

theorem penalty_bound (pc : 0 < C) (pn : 0 < n) (pt : 0 < t) (pr : 0 < r)
    (fit : H^2*C*((K+2)*t)^2 ≤ r) (time : r*B ≤ (K+1)*t*n)
    (small : 2^((K+2)*t+t)*m ≤ n) (lists : 2*H*C ≤ t)
    (miss : ratio K ^ H ≤ 1/C) :
    penalty n r B ((K+2)*t) m H ≤ 4 / C := by
  have a : (r:ℝ)*(B/(n:ℝ)) ≤ ↑((K+1)*t) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast time
  have u := collision_bound pc pr fit (a.trans (by exact_mod_cast Nat.mul_le_mul_right t (show K+1 ≤ K+2 by omega)))
  have e : missRate n r B ((K+2)*t) H ≤ 1/C := by
    apply le_trans _ miss
    apply pow_le_pow_left₀ (by positivity)
    refine (div_le_div_of_nonneg_right a (by positivity)).trans_eq ?_
    unfold ratio
    push_cast
    field_simp
  have v : (H:ℝ)*(m/(n:ℝ)*2^((K+2)*t))*2 ≤ 1/C := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have z := Nat.mul_le_mul_left (2^((K+2)*t)) (lists.trans Nat.lt_two_pow_self.le)
    rw [← pow_add] at z
    have y := (Nat.mul_le_mul_right m z).trans small
    rw [show 2^((K+2)*t)*(2*H*C)*m = H*(m*2^((K+2)*t))*2*C by ring] at y
    exact_mod_cast y
  unfold penalty loss
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))
    u) v).trans_eq (by ring)

theorem collision_fit (hd : 8 ≤ t) (hh : H ≤ t) (cd : C ≤ t)
    (fit : 128*((K+4)*t)+4 ≤ 2^t) : H^2*C*((K+2)*t)^2 ≤ blocks t := by
  have a := (Nat.pow_le_pow_left hh 2).trans (square_le_power (by omega))
  have b := cd.trans Nat.lt_two_pow_self.le
  have d : (K+2)*t ≤ 2^t := by simp only [add_mul] at fit ⊢; omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul a b) (Nat.pow_le_pow_left d 2)).trans_eq ?_
  rw [← pow_mul,← pow_add,← pow_add,blocks,show t+t+t*2 = 4*t by omega]

theorem record_bound {w : ℕ} (pc : 0 < C) (cd : C ≤ t)
    (width : w ≤ 2^S) (fit : (S+2*H)*r+2*D+t ≤ b) :
    ((w:ℝ)*(2^H*2^H))^r * (2^(2*D) * ((2:ℝ)^b)⁻¹) ≤ 1 / (C:ℝ) := by
  rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have z : w*(2^H*2^H) ≤ 2^(S+2*H) := by rw [pow_add,two_mul,pow_add]; exact Nat.mul_le_mul_right _ width
  have u := Nat.mul_le_mul (Nat.mul_le_mul_right (2^(2*D)) (Nat.pow_le_pow_left z r))
    (cd.trans Nat.lt_two_pow_self.le)
  rw [← pow_mul,← pow_add (2:ℕ) ((S+2*H)*r),← pow_add (2:ℕ) (_+2*D)] at u
  exact_mod_cast u.trans (Nat.pow_le_pow_right (by decide) fit)

theorem deterministic {Q : Type} [Fintype Q] [NeZero H] (P : Program (Fin (data N c)) Bit Q)
    (out : Q → Bit) {s : Seed Bit (width (index N c))} (ctl : controls N c s)
    (sc : Budget K (data N c) t S b) (den : denominator (3*c) ≤ t)
    (pc : 0 < C) (cd : C ≤ t) (hh : H ≤ t) (lists : 2*H*C ≤ t)
    (miss : ratio K ^ H ≤ 1/C) (hw : Fintype.card Q ≤ 2^S)
    (cap : T ≤ K*t*data N c) :
    ‖𝔼 x, character (out (P.state x T)) * character (evaluate N c x s)‖ ≤ 6 / C := by
  have hd := sc.large
  have hb := sc.positive
  have hr : blocks t ≤ data N c := by
    unfold blocks
    exact (Nat.pow_le_pow_right (by decide) (by rw [add_mul]; omega : 4*t ≤ (8*K+40)*t)).trans
      ((Nat.le_mul_of_pos_right _ hb).trans sc.low)
  have pr : 0 < blocks t := by unfold blocks; positivity
  have hn := pr.trans_le hr
  have : Nonempty (Fin (data N c)) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨B,hB,time⟩ := round_blocks pr hr (by omega) cap
  obtain ⟨hm,mn,rate,small⟩ := sc.free_bounds
  have hard := box_small ctl (sc.rank_size den) (by omega) sc.fit
    (by rw [add_mul]; omega) hb hm mn rate sc.space
  have h := P.list_time_bound H B (free K b t) ((K+2)*t) (fun q => character (out q)) hB
    (by positivity) (fun _ => (character.norm_apply _).le) (fun _ => (character.norm_apply _).le) hard
  rw [Fintype.card_fin] at h
  have fit := collision_fit hd hh cd sc.fit
  refine h.trans ((add_le_add (penalty_bound pc hn (by omega) pr fit time small lists miss)
    (record_bound pc cd hw (sc.records_fit hh))).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end ProbeBounds.Time.Sharp
