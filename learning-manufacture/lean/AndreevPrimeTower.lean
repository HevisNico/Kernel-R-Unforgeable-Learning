module

public import AndreevReduction
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

/-! # A single tower of progressions suffices

The matrix construction needs only primes above a threshold with
a specified 3-part and a factor four in the group order. An elementary
cyclotomic construction gives an unconditional stopping bound. It is
exponential in the threshold. A polynomial bound on the same scan only
needs the quantitative estimate for moduli 12 times a power of three.
-/

@[expose] public section
namespace Andreev.Tower

def step (k : ℕ) := 12 * 3^k

def Estimate (c L : ℕ) : Prop :=
  ∀ k, ∃ p : ℕ, p.Prime ∧ step k ∣ p-1 ∧ p ≤ c * step k ^ L

theorem step_large (k : ℕ) : 1 < step k := by
  have : 0 < 3^k := Nat.pow_pos (by decide)
  unfold step
  omega

theorem of_general {c L : ℕ} (h : PrimeBound c L) : Estimate c L :=
  fun k => h _ (step_large k)

private theorem full_order {K : Type} [Field K] {z : K}
    (eq : z^4 + 1 = z^2) (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    orderOf z = 12 := by
  have six : z^6 = -1 := by linear_combination (z^2 + 1) * eq
  have four : z^4 ≠ 1 := by
    intro he
    have e : z^2 = 2 := by rw [← eq, he]; norm_num
    have en := congrArg (· ^ 2) e
    rw [← pow_mul, show 2*2 = 4 by decide, he] at en
    apply h₃
    linear_combination -en
  have notSix : z^6 ≠ 1 := by
    intro he
    apply h₂
    linear_combination six - he
  have dv : orderOf z ∣ 4 * 3 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*3 = 6*2 by decide, pow_mul, six]
    simp
  obtain ⟨a, b, ha, hb, eqab⟩ := Nat.dvd_mul.mp dv
  rcases (Nat.dvd_prime Nat.prime_three).mp hb with rfl | rfl
  · apply (four (orderOf_dvd_iff_pow_eq_one.mp _)).elim
    simpa [← eqab] using ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp ha
  by_cases top : j = 2
  · rw [← eqab, top]; decide
  · have h : 2^j ∣ 2^1 := pow_dvd_pow _ (by omega)
    apply (notSix (orderOf_dvd_iff_pow_eq_one.mp _)).elim
    rw [← eqab]
    exact Nat.mul_dvd_mul h (dvd_refl 3)

private theorem lift_order {K : Type} [Field K] (x : K) (k : ℕ)
    (ord : orderOf (x ^ (3 ^ k)) = 12) {n : ℕ} (e : x^n = 1) : step k ∣ n := by
  induction k generalizing n x with
  | zero =>
    simp only [pow_zero, pow_one] at ord
    simpa [step, ord] using orderOf_dvd_of_pow_eq_one e
  | succ k ih =>
    have d : 12 ∣ n := by
      rw [← ord]
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul, mul_comm, pow_mul, e, one_pow]
    obtain ⟨r, rfl⟩ := dvd_trans (by decide : 3 ∣ 12) d
    have next : (x ^ 3) ^ r = 1 := by rw [← pow_mul, e]
    have sub : orderOf ((x ^ 3) ^ (3 ^ k)) = 12 := by rw [← pow_mul, ← pow_succ', ord]
    have f := ih (x^3) sub next
    rw [show step (k+1) = 3 * step k by unfold step; ring]
    exact Nat.mul_dvd_mul_left _ f

/-- A prime divisor of the twelfth cyclotomic polynomial evaluated
at 6 raised to a power of three has the required order. -/
theorem supply (k : ℕ) :
    ∃ p : ℕ, p.Prime ∧ step k ∣ p - 1 ∧ p ≤ 6^(4 * 3^k) := by
  let a := 6^(3^k)
  let N := a^4 + 1 - a^2
  have ha : 6 ≤ a := Nat.le_self_pow (by positivity) _
  have lt : a^2 < a^4 := Nat.pow_lt_pow_right (by omega) (by decide)
  have hn : 1 < N := by unfold N; omega
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have : Fact p.Prime := ⟨hp⟩
  have eq : ((6 : ZMod p)^(3^k))^4 + 1 = ((6 : ZMod p)^(3^k))^2 := by
    have h := (ZMod.natCast_eq_zero_iff N p).mpr (Nat.minFac_dvd N)
    rw [show N = a^4 + 1 - a^2 from rfl, Nat.cast_sub (by omega), sub_eq_zero] at h
    simpa [a] using h
  have nz : (6 : ZMod p) ≠ 0 := by
    intro e
    simp [e, zero_pow (show 3^k ≠ 0 by positivity)] at eq
  have ne : (2 : ZMod p) * 3 ≠ 0 := by convert nz using 1; norm_num
  have ord := full_order eq (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)
  refine ⟨p, hp, lift_order 6 k ord (ZMod.pow_card_sub_one_eq_one nz), ?_⟩
  apply (Nat.minFac_le (show 0 < N by omega)).trans
  rw [mul_comm 4, pow_mul]
  have : 0 < a^2 := by positivity
  change N ≤ a^4
  unfold N
  omega

end Andreev.Tower
