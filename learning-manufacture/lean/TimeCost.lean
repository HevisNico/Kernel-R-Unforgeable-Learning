module

public import TimeScale

/-! Block rounding and the error budget under a width cap. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open Binary Quartic
open scoped BigOperators
variable {n N c D S b C T r B m : ℕ}

theorem round_blocks (pc : 0 < C) (pr : 0 < r) (cap : 2*T*C ≤ D*n)
    (room : 2*r*C ≤ D*n) : ∃ B, T ≤ r*B ∧ r*B*C ≤ D*n := by
  let B := D*n / (r*C)
  have low : (r*C)*B ≤ D*n := Nat.mul_div_le _ _
  have high := Nat.lt_mul_of_div_lt (show D*n / (r*C) < B+1 from Nat.lt_succ_self _)
    (by positivity)
  rw [add_mul,one_mul,mul_comm B] at high
  refine ⟨B,?_,by rw [mul_right_comm]; exact low⟩
  apply Nat.le_of_mul_le_mul_right _ pc
  rw [mul_right_comm]
  rw [mul_assoc] at cap room
  omega

theorem loss_bound (pc : 0 < C) (pn : 0 < n) (pd : 0 < D)
    (room : D^2 ≤ r) (time : r*B*C ≤ D*n) : loss n r B D ≤ 3 / C := by
  have pn' : 0 < (n:ℝ) := by positivity
  have pc' : 0 < (C:ℝ) := by positivity
  have pd' : 0 < (D:ℝ) := by positivity
  let z := (B:ℝ)/n
  have a : (r:ℝ)*z*C ≤ D := by
    unfold z
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ pn']
    exact_mod_cast time
  have e : (r:ℝ)*z/D ≤ 1 / (C:ℝ) := by
    rw [div_le_div_iff₀ pd' pc',one_mul]
    exact a
  have u : (D:ℝ)*z ≤ 1 := by
    apply le_of_mul_le_mul_left _ pd'
    rw [← mul_assoc,← sq,mul_one]
    have l : (D:ℝ)^2 ≤ r := by exact_mod_cast room
    exact (mul_le_mul_of_nonneg_right l (by unfold z; positivity)).trans
      ((le_mul_of_one_le_right (by unfold z; positivity) (show (1:ℝ) ≤ C by exact_mod_cast pc)).trans a)
  have y : (r:ℝ)*z*z ≤ 1 / (C:ℝ) := by
    rw [le_div_iff₀ pc',mul_right_comm]
    exact (mul_le_mul_of_nonneg_right a (by unfold z; positivity)).trans u
  change (r:ℝ)*z/D + r*z/D + r*z*z ≤ _
  exact (add_le_add (add_le_add e e) y).trans_eq (by ring)

theorem penalty_bound (pc : 0 < C) (cd : C ≤ D) (pn : 0 < n)
    (room : D^2 ≤ r) (time : r*B*C ≤ D*n) (small : 2^(2*D)*m ≤ n) :
    penalty n r B D m ≤ 5 / C := by
  have c : C ≤ 2^D := cd.trans Nat.lt_two_pow_self.le
  have t : (m:ℝ)/n*2^D ≤ 1 / (C:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h := Nat.mul_le_mul_left (m*2^D) c
    rw [mul_assoc m _ (2^D),← pow_add,← two_mul,mul_comm m (2^(2*D))] at h
    exact_mod_cast h.trans small
  unfold penalty
  exact (add_le_add (loss_bound pc pn (pc.trans_le cd) room time)
    (mul_le_mul_of_nonneg_right t (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

theorem record_bound {w : ℕ} (pc : 0 < C) (cd : C ≤ D)
    (width : w ≤ 2^S) (fit : (S+2)*r+2*D+D ≤ b) :
    ((w:ℝ)*4)^r * (2^(2*D) * ((2:ℝ)^b)⁻¹) ≤ 1 / (C:ℝ) := by
  rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have z : w*4 ≤ 2^(S+2) := by rw [pow_add]; exact Nat.mul_le_mul_right _ width
  have u := Nat.mul_le_mul (Nat.mul_le_mul_right (2^(2*D)) (Nat.pow_le_pow_left z r))
    (cd.trans Nat.lt_two_pow_self.le)
  rw [← pow_mul,← pow_add,← pow_add] at u
  exact_mod_cast u.trans (Nat.pow_le_pow_right (by decide) fit)

theorem deterministic {Q : Type} [Fintype Q] (P : Program (Fin (data N c)) Bit Q)
    (out : Q → Bit) {s : Seed Bit (width (index N c))} (ctl : controls N c s)
    (sc : Scale (data N c) D S b) (den : denominator (3*c) ≤ D)
    (pc : 0 < C) (cd : C ≤ D) (hw : Fintype.card Q ≤ 2^S)
    (cap : 2*T*C ≤ D*data N c) :
    ‖𝔼 x, character (out (P.state x T)) * character (evaluate N c x s)‖ ≤ 6 / C := by
  let n := data N c
  have hd := sc.large
  have hb := sc.positive
  have low := sc.low
  have hn : 0 < data N c := lt_of_lt_of_le (by positivity) low
  have : Nonempty (Fin (data N c)) := Fin.pos_iff_nonempty.mp hn
  have hr : 2 * blocks D ≤ n := by
    unfold blocks
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide) (by omega : 4*D+1 ≤ 48*D)).trans
      ((Nat.le_mul_of_pos_right _ hb).trans low)
  have room : 2 * blocks D * C ≤ D * n :=
    (Nat.mul_le_mul hr cd).trans_eq (mul_comm _ _)
  obtain ⟨B,hB,time⟩ := round_blocks pc (by unfold blocks; positivity) cap room
  obtain ⟨hm,mn,rate,small⟩ := sc.free_bounds
  have hard := box_small ctl (sc.rank_size den) (by omega) hb hm mn rate low
  have t := P.time_bound B (free b D) D (fun q => character (out q)) hB
    (by omega) (fun _ => (character.norm_apply _).le) (fun _ => (character.norm_apply _).le) hard
  rw [Fintype.card_fin] at t
  have fit : D^2 ≤ blocks D := (square_le_power (by omega : 4 ≤ D)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact t.trans ((add_le_add (penalty_bound pc cd hn fit time small)
    (record_bound pc cd hw sc.records_fit)).trans_eq (by ring))

end ProbeBounds.Time
