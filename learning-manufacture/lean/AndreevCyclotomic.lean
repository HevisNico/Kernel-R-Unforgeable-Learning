module

public import AndreevRank
public import Mathlib.FieldTheory.KummerExtension

/-! # The binary cyclotomic factors for powers of three

Cubing gives the exact power of three dividing 4^(3^i) - 1. This
determines the order of two and forces every irreducible divisor of
the corresponding geometric sum to have its full degree.
-/

@[expose] public section
noncomputable section
namespace Andreev.Cyclotomic
open Rank Polynomial

theorem cube_step (i : ℕ) :
    ∃ k : ℕ, 4 ^ (3 ^ i) = 1 + 3 ^ (i+1) * (1 + 3 * k) := by
  induction i with
  | zero => exact ⟨0, by decide⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 3 ^ i * (1+3*k)^2 + (3 ^ i)^2 * (1+3*k)^3, ?_⟩
    rw [pow_succ 3 i, pow_mul, hk, pow_succ 3 i]
    ring

theorem four_order (i : ℕ) : orderOf (4 : ZMod (3 ^ (i+1))) = 3 ^ i := by
  have one : (4 : ZMod (3 ^ (i+1))) ^ (3 ^ i) = 1 := by
    obtain ⟨k, hk⟩ := cube_step i
    have e := congrArg (fun n : ℕ => (n : ZMod (3 ^ (i+1)))) hk
    have h3 : (3 : ZMod (3 ^ (i+1))) ^ (i+1) = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (i+1))
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, h3,
      zero_mul, add_zero, Nat.cast_ofNat] using e
  cases i with
  | zero => rw [pow_zero, orderOf_eq_one_iff]; simpa using one
  | succ i =>
    apply orderOf_eq_prime_pow _ one
    intro he
    have small : 3 ^ (i+1+1) ∣ 4 ^ (3 ^ i) - 1 := by
      apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 4))).mp
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using he.symm
    obtain ⟨k, hk⟩ := cube_step i
    rw [hk, Nat.add_sub_cancel_left, pow_succ 3 (i+1)] at small
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity) small
    omega

theorem exponent {i d : ℕ} (h : 3 ^ (i+1) ∣ 2 ^ d - 1) : 2 * 3 ^ i ∣ d := by
  have hm := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mpr h
  have even : 2 ∣ d := by
    have o : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime_pow (n := 0) (p := 2)
      (by decide) (by decide)
    rw [← o, orderOf_dvd_iff_pow_eq_one]
    have he := (ZMod.natCast_eq_natCast_iff _ _ 3).mpr
      (hm.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero i)))
    simpa using he.symm
  obtain ⟨m, rfl⟩ := even
  apply Nat.mul_dvd_mul_left
  rw [← four_order i, orderOf_dvd_iff_pow_eq_one]
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl] at hm
  have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  simpa using this.symm

def phi (i : ℕ) : Bit[X] := X ^ (2 * 3 ^ i) + (X ^ (3 ^ i) + 1)

theorem degree (i : ℕ) : (phi i).natDegree = 2 * 3 ^ i := by
  have h : 0 < 3 ^ i := pow_pos (by decide) _
  rw [phi, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  rw [natDegree_X_pow, natDegree_one, natDegree_X_pow]
  omega

theorem card {f : Bit[X]} (hf : f ≠ 0) : Nat.card (AdjoinRoot f) = 2 ^ f.natDegree := by
  let b := AdjoinRoot.powerBasis hf
  rw [Nat.card_congr b.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
  simp [b, AdjoinRoot.powerBasis_dim, Bit, Nat.card_eq_fintype_card, ZMod.card]

theorem relation {A : Type} [Field A] [Algebra Bit A] {x : A}
    (i : ℕ) (e : x ^ (2 * 3 ^ i) + (x ^ (3 ^ i) + 1) = 0) :
    orderOf x = 3 ^ (i + 1) := by
  rw [mul_comm 2, pow_mul] at e
  apply orderOf_eq_prime_pow
  · intro h
    rw [h, one_pow, ← add_assoc, one_add_one_eq_two] at e
    have two : (2 : A) = 0 := by
      have h := congrArg (algebraMap Bit A) (show (2 : Bit) = 0 by decide)
      simpa only [map_ofNat, map_zero] using h
    rw [two, zero_add] at e
    exact one_ne_zero e
  · rw [pow_succ, pow_mul]
    apply sub_eq_zero.mp
    calc
      _ = (x ^ (3 ^ i) - 1) * ((x ^ (3 ^ i)) ^ 2 + (x ^ (3 ^ i) + 1)) := by ring
      _ = 0 := by rw [e, mul_zero]

theorem divisor {i : ℕ} {f : Bit[X]} (hf : Irreducible f) (dvd : f ∣ phi i) :
    2 * 3 ^ i ≤ f.natDegree := by
  have : Fact (Irreducible f) := ⟨hf⟩
  let x := AdjoinRoot.root f
  have e := AdjoinRoot.mk_eq_zero.mpr dvd
  simp only [phi, map_add, map_one, map_pow, AdjoinRoot.mk_X] at e
  have ord : orderOf x = 3 ^ (i+1) := relation i e
  have hx : x ≠ 0 := by
    have one : x ^ (3 ^ (i+1)) = 1 := by rw [← ord, pow_orderOf_eq_one]
    intro zero
    rw [zero, zero_pow (pow_ne_zero _ (by decide))] at one
    exact zero_ne_one one
  have hu : (Units.mk0 x hx) ^ Nat.card (AdjoinRoot f)ˣ = 1 := pow_card_eq_one'
  rw [Nat.card_units, card hf.ne_zero] at hu
  have ho : orderOf x ∣ 2 ^ f.natDegree - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using congrArg Units.val hu
  rw [ord] at ho
  exact Nat.le_of_dvd hf.natDegree_pos (exponent ho)

theorem irreducible (i : ℕ) : Irreducible (phi i) := by
  have pos : 0 < (phi i).natDegree := by rw [degree]; exact Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hn : phi i ≠ 0 := by intro e; simp [e] at pos
  have nu : ¬ IsUnit (phi i) := by
    intro hu
    obtain ⟨a, _, he⟩ := Polynomial.isUnit_iff.mp hu
    rw [← he, natDegree_C] at pos
    omega
  obtain ⟨f, hf, hd⟩ := WfDvdMonoid.exists_irreducible_factor nu hn
  exact (associated_of_dvd_of_natDegree_le hd hn ((degree i).le.trans (divisor hf hd))).irreducible hf

end Andreev.Cyclotomic
