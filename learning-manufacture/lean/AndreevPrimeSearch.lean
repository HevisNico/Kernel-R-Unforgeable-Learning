module

public import AndreevPrimeTower

/-! # The least admissible field order

Scan the same progression as in the construction, independently of any
upper bound. A single tower of moduli supplies both the stopping proof
and the transfer of a polynomial bound to the returned prime.
-/

@[expose] public section
namespace Andreev.Tower

def orbit (v b : ℕ) := 3 ^ Nat.clog 3 (max 3 (max (3*v+1) b))

theorem orbit_spec (v b : ℕ) :
    (∃ h : ℕ, orbit v b = 3^h) ∧ 3 ≤ orbit v b ∧ 3*v+1 ≤ orbit v b ∧
      b ≤ orbit v b ∧ orbit v b ≤ 9 * (v + b + 1) := by
  let m := max 3 (max (3*v+1) b)
  have hlo : m ≤ orbit v b := Nat.le_pow_clog (by decide) _
  have hx : 1 < m := by unfold m; omega
  have hh : orbit v b = 3 * 3^(Nat.clog 3 m).pred := by
    rw [← pow_succ', Nat.succ_eq_add_one _ |>.symm, Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 3) hx)]
    rfl
  have hhi := Nat.pow_pred_clog_lt_self (by decide : 1 < 3) hx
  have : orbit v b < 3*m := hh.trans_lt (Nat.mul_lt_mul_of_pos_left hhi (by decide))
  unfold m at hlo this
  exact ⟨⟨_, rfl⟩, by omega, by omega, by omega, by omega⟩

def threshold (v b : ℕ) := modulus (v+1) (orbit v b)

def index (v b : ℕ) := (Nat.clog 3 (threshold v b)).pred

def eligible (v b p : ℕ) := p.Prime ∧ threshold v b < p ∧ 4 * orbit v b ∣ p - 1

instance (v b : ℕ) : DecidablePred (eligible v b) := fun _ => by
  unfold eligible
  infer_instance

variable {v b p m c L : ℕ}

theorem threshold_bounds (v b : ℕ) :
    orbit v b ≤ threshold v b ∧ threshold v b ≤ (528768 * (v+b+1)^3)^2 := by
  obtain ⟨_, lo, _, _, hi⟩ := orbit_spec v b
  have hr := room (v := v+1) (Nat.succ_pos _) lo
  constructor
  · have hm : 4 * orbit v b ∣ threshold v b := modulus_dvd _ _
    have ht : 0 < threshold v b := lt_of_le_of_lt (Nat.zero_le _) hr
    have := Nat.le_of_dvd ht hm
    omega
  · apply Nat.pow_le_pow_left
    calc
      _ ≤ 6528 * (v+b+1) * (9*(v+b+1))^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hi _)
      _ = _ := by ring

theorem index_spec (v b : ℕ) :
    4 * orbit v b ∣ step (index v b) ∧ threshold v b ≤ step (index v b) ∧
      step (index v b) ≤ 12 * threshold v b := by
  obtain ⟨⟨h, he⟩, low, _⟩ := orbit_spec v b
  have hle := (threshold_bounds v b).1
  have ht : 1 < threshold v b := by omega
  have up : 3^(index v b) < threshold v b := Nat.pow_pred_clog_lt_self (by decide) ht
  have lo : threshold v b ≤ 3^(index v b + 1) := by
    rw [index, Nat.succ_eq_add_one _ |>.symm, Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 3) ht)]
    exact Nat.le_pow_clog (by decide) _
  have u := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (he ▸ hle.trans lo :
    3^h ≤ 3^(index v b + 1))
  refine ⟨?_, ?_, Nat.mul_le_mul_left _ up.le⟩
  · rw [he, show step (index v b) = 4 * 3^(index v b + 1) by unfold step; ring]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ u)
  · rw [pow_succ] at lo
    unfold step
    omega

theorem eligible_of_step (hp : p.Prime) (hd : step (index v b) ∣ p - 1) :
    eligible v b p := by
  obtain ⟨div, lo, _⟩ := index_spec v b
  have h := lo.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd)
  exact ⟨hp, by have := hp.one_lt; omega, div.trans hd⟩

theorem exists_eligible (v b : ℕ) : ∃ p, eligible v b p := by
  obtain ⟨p, hp, hd, _⟩ := supply (index v b)
  exact ⟨p, eligible_of_step hp hd⟩

def field (v b : ℕ) := Nat.find (exists_eligible v b)

theorem correct (v b : ℕ) : eligible v b (field v b) :=
  Nat.find_spec (exists_eligible v b)

theorem least (hp : eligible v b p) : field v b ≤ p :=
  Nat.find_min' (exists_eligible v b) hp

theorem parameters (hm : m ≤ 3*v+1) (b : ℕ) :
    Parameters (v+1) m (orbit v b) (dim (v+1) (orbit v b)) (field v b) := by
  obtain ⟨pow, lo, hi, _⟩ := orbit_spec v b
  obtain ⟨_, size, div⟩ := correct v b
  exact ⟨Nat.succ_pos _, pow, lo, hm.trans hi, div, size, le_rfl,
    (room (Nat.succ_pos _) lo).trans size⟩

theorem stopping (v b : ℕ) : field v b ≤ 6^(4 * threshold v b) := by
  obtain ⟨p, hp, hd, sz⟩ := supply (index v b)
  have hi := (index_spec v b).2.2
  unfold step at hi
  exact (least (eligible_of_step hp hd)).trans
    (sz.trans (Nat.pow_le_pow_right (by decide) (by omega)))

def budget (v b c L : ℕ) := c * (12 * (528768 * (v+b+1)^3)^2)^L

theorem polynomial (h : Estimate c L) (v b : ℕ) : field v b ≤ budget v b c L := by
  obtain ⟨p, hp, hd, sz⟩ := h (index v b)
  apply (least (eligible_of_step hp hd)).trans
  exact sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((index_spec v b).2.2.trans (Nat.mul_le_mul_left _ (threshold_bounds v b).2)) _))

end Andreev.Tower
