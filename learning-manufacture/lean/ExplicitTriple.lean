module

public import TripleLengths
public import TriSumRouting

/-! Theorem B on the explicit family, at every admissible large length. -/
@[expose] public section
namespace GrowingDegree.Triple
open Filter TriSum

def radius (n : ℕ) := height n / 16

theorem parameters_B : ∀ᶠ q : ℕ in atTop,
    2 ≤ degree eta (3*q) ∧
    59 * 4^needed (degree eta (3*q)) ≤ 2^radius (3*q) ∧
    (↑(4*q) : ℝ)*(1/2:ℝ)^degree eta (3*q) ≤ target eta (3*q) ∧
    25*(2*((radius (3*q)+1+(radius (3*q)+1)+1)+1)+1+1) < Family.scale q := by
  have pos : 0 < eta := by unfold eta; norm_num
  have hd : Tendsto (fun n : ℕ => (n:ℝ)^eta) atTop atTop :=
    (tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop
  have tend : Tendsto (fun q : ℕ => 3*q) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun q h => by omega
  filter_upwards [tend.eventually parameters,tend.eventually (hybrid_rate pos),
    tend.eventually (hd.eventually (eventually_ge_atTop 2)),eventually_ge_atTop 1]
    with q par rate large hq
  obtain ⟨_,hh,room,_⟩ := par
  refine ⟨Nat.le_floor (by simpa using large),?_,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ (by decide : 59 ≤ 2^6)).trans ?_
    rw [show 4=2^2 by decide, ← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold radius; omega)
  · refine le_trans ?_ (rate.trans (half_le_self (target_pos eta (3*q)).le))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 4*q ≤ 2*(3*q) by omega)
  · have u := Nat.lt_pow_succ_log_self (by decide : 1<2) q
    have e := Nat.log_lt_of_lt_pow (by omega : 3*q ≠ 0)
      (show 3*q < 2^(Nat.log 2 q+1+2) by rw [pow_add]; omega)
    unfold radius Family.scale
    unfold height at *
    omega

theorem explicit_B : ∀ᶠ q : ℕ in atTop,
    Simple (Family.host q) ∧ Regular (Family.host q) ∧
    Fools (Family.host q) (degree eta (3*q)) (↑(4*q)*(1/2:ℝ)^degree eta (3*q)) ∧
    Fools (Family.host q) (degree eta (3*q)) (target eta (3*q)) := by
  filter_upwards [parameters_B] with q par
  obtain ⟨hd,room,rate,size⟩ := par
  have h := girth_bound (Family.clean size) hd room
  exact ⟨simple (Family.clean size),Family.regular q,h,fun pin T ht => (h pin T ht).trans rate⟩

end GrowingDegree.Triple
