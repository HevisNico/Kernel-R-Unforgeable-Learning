module

public import TripleCollision
public import TripleTail
public import ExplicitTriple

/-! The two switching estimates hold throughout the logarithmic
radius used to route the group word. -/
@[expose] public section
namespace GrowingDegree.Triple
open Filter Config
open TriSum (height)
open Expansion (scale)

theorem width_limit : Tendsto (fun n => width (radius n)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (2^(512*(16*b+1)))] with n h
  have g := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  have le : b ≤ radius n := by unfold radius height; omega
  have u := Nat.lt_two_pow_self (n := radius n+1)
  have e := Nat.pow_le_pow_left (by decide : 2 ≤ 12) (radius n+1)
  unfold width
  omega

theorem window : ∀ᶠ n : ℕ in atTop, 432 ≤ n ∧ width (radius n) ≤ n ∧
    scale^2 * (width (radius n)^3 + 12 * width (radius n)) ≤ n := by
  filter_upwards [eventually_ge_atTop 432,eventually_ge_atTop (2^128)] with n hn h
  have g := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  let w := width (radius n)
  have wp : 0 < w := by unfold w width; positivity
  have ww : w ≤ w^3 := by simpa using Nat.pow_le_pow_right wp (by decide : 1 ≤ 3)
  have bound : w ≤ 2^(6+4*(radius n+1)) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by decide : 36 ≤ 2^6)
      (Nat.pow_le_pow_left (by decide : 12 ≤ 2^4) _)
  have lim : 2^38 * w^3 ≤ n := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 3)).trans ?_
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_of_le_log (by omega)
    unfold radius height
    omega
  change _ ∧ w ≤ n ∧ scale^2 * (w^3 + 12 * w) ≤ n
  unfold scale
  exact ⟨hn,by omega,by omega⟩

end GrowingDegree.Triple
