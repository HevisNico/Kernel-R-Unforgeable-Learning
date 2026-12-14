module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.Ring

/-! The binary coordinate field for seed lengths twice a power of three. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Binary
open Polynomial

theorem lift_three (j : ℕ) :
    ∃ u : ℕ, 4^(3^j) = 1 + 3^(j+1)*u ∧ ¬ 3 ∣ u := by
  induction j with
  | zero => exact ⟨1,rfl,by decide⟩
  | succ j ih =>
    obtain ⟨u,h,ne⟩ := ih
    refine ⟨u + 3*(3^j*u^2 + (3^j)^2*u^3),?_,?_⟩
    · rw [pow_succ 3 j,pow_mul,h]
      ring
    exact fun d => ne ((Nat.dvd_add_iff_left (dvd_mul_right 3 _)).mpr d)

theorem power_iff (j m : ℕ) (h : Nat.Coprime 2 (3^(j+1))) :
    ZMod.unitOfCoprime 2 h ^ m = 1 ↔ 2^m ≡ 1 [MOD 3^(j+1)] := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  constructor
  · intro e
    simpa only [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Units.val_one] using
      congrArg Units.val e
  intro e
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Units.val_one] using e

theorem order (j : ℕ) (h : Nat.Coprime 2 (3^(j+1))) :
    orderOf (ZMod.unitOfCoprime 2 h) = 2*3^j := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
  · rw [power_iff,pow_mul,show 2^2 = (4:ℕ) by decide]
    obtain ⟨u,e,_⟩ := lift_three j
    rw [e]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _) |>.symm
  intro p hp d
  rw [ne_eq,power_iff]
  rcases hp.dvd_mul.mp d with a|a
  · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp a
    subst p
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    intro bad
    have g := bad.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero j))
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,
      show ((2:ℕ) : ZMod 3) = -1 by decide,((by decide : Odd (3:ℕ)).pow).neg_one_pow] at g
    exact (by decide : (-1 : ZMod 3) ≠ 1) g
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow a)
  subst p
  cases j with
  | zero => simp at a
  | succ j =>
    rw [pow_succ 3 j,← mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 3),
      pow_mul,show 2^2 = (4:ℕ) by decide]
    obtain ⟨u,e,ne⟩ := lift_three j
    rw [e]
    intro bad
    have t := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp bad.symm
    rw [Nat.add_sub_cancel_left,pow_succ 3 (j+1)] at t
    exact ne (Nat.dvd_of_mul_dvd_mul_left (by positivity) t)

def width (j : ℕ) := 2*3^j

def modulus (j : ℕ) : (ZMod 2)[X] := X ^ width j + X ^ (3^j) + 1

theorem cyclo (j : ℕ) : modulus j = cyclotomic (3^(j+1)) (ZMod 2) := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_three,modulus,width,mul_comm 2,pow_mul]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one]
  ring

theorem degree (j : ℕ) : (modulus j).natDegree = width j := by
  rw [cyclo,natDegree_cyclotomic,Nat.totient_prime_pow_succ Nat.prime_three,width,mul_comm 2]

theorem irreducible (j : ℕ) : Irreducible (modulus j) := by
  have hn : ¬ 2 ∣ 3^(j+1) := fun d => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow d)
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hn (dvd_of_eq (cyclo j))
  rw [degree,order,width]

end ProbeBounds.Binary
