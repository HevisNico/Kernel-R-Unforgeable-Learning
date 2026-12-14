module

public import CubePorts
public import CubeCover
public import ExplicitTriple

/-! The length of the left chain suffices to hold the selector.
The matching layer is accounted for by doubling the routing radius. -/
@[expose] public section
namespace GrowingDegree.Cube
open Triple Filter
open TriSum (degree eta target needed)

def depth (l : ℕ) := 2*radius (30*l+3)

def Ready (l : ℕ) := 0 < l ∧ 25*(2*(depth l+1)+1+1) < Family.scale (count l)

theorem enough (l : ℕ) (hl : 0 < l) : 2^radius (30*l+3) ≤ l := by
  have u := Nat.lt_pow_succ_log_self (by decide : 1 < 2) l
  have e := Nat.log_lt_of_lt_pow (by omega : 30*l+3 ≠ 0)
    (show 30*l+3 < 2^(Nat.log 2 l+1+6) by rw [pow_add]; omega)
  exact Nat.pow_le_of_le_log (by omega) (by unfold radius TriSum.height; omega)

theorem parameters : ∀ᶠ l : ℕ in atTop, Ready l ∧
    2 ≤ degree eta (30*l+3) ∧
    59 * 4^needed (degree eta (30*l+3)) ≤ l ∧
    59 * 4^needed (degree eta (30*l+3)) ≤ 2^(depth l/2) ∧
    ↑(3*count l)*(1/2:ℝ)^degree eta (30*l+3) + (1/2:ℝ)^degree eta (30*l+3)
      ≤ target eta (30*l+3) := by
  have t : Tendsto (fun l : ℕ => 10*l+1) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun l h => by omega
  filter_upwards [t.eventually parameters_B,eventually_ge_atTop 1] with l par hl
  obtain ⟨hd,hk,rate,hg⟩ := par
  rw [show 3*(10*l+1) = 30*l+3 by omega] at hd hk rate hg
  have sc : Family.scale (10*l+1) ≤ Family.scale (count l) :=
    Nat.div_le_div_right (Nat.log_mono_right (by unfold count; omega))
  refine ⟨⟨hl,by unfold depth; omega⟩,hd,hk.trans (enough l hl),?_,?_⟩
  · simpa only [depth,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hk
  refine le_trans ?_ rate
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 3*count l+1 ≤ 4*(10*l+1) by unfold count; omega)

end GrowingDegree.Cube
