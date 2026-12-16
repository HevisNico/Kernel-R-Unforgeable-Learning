module

public import AndreevPowerEstimate
public import AndreevRoughMean

/-! # Proper prime powers in the two-factor identity

A finite geometric estimate gives a bound for the discarded weights
that is uniform in the upper cutoff. The factor counting the residue
classes is absorbed by the lower cutoff on prime bases.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_apply_pow)

theorem onPrimes_eq (Y m : ℕ) (hp : m.Prime) : onPrimes Y m = retained Y m := by
  simp [onPrimes, retained, primePart, coefficient, hp, vonMangoldt_apply_prime hp, ell]

theorem onPrimes_zero (Y m : ℕ) (h : ¬m.Prime) : onPrimes Y m = 0 := by
  simp [onPrimes, primePart, coefficient, h]

theorem onPrimes_bounds (Y m : ℕ) : 0 ≤ onPrimes Y m ∧ onPrimes Y m ≤ retained Y m := by
  by_cases hp : m.Prime
  · rw [onPrimes_eq Y m hp]
    exact ⟨retained_pos _ _, le_rfl⟩
  · rw [onPrimes_zero Y m hp]
    exact ⟨le_rfl, retained_pos _ _⟩

theorem proper_cover {Y : ℕ} (hy : 0 < Y) (n : ℕ) :
    partialSum (retained Y) n - partialSum (onPrimes Y) n ≤ (ell Y + 2) / Y := by
  let w (m : ℕ) := retained Y m - onPrimes Y m
  have eq : partialSum w n = partialSum (retained Y) n - partialSum (onPrimes Y) n :=
    sum_sub_distrib _ _
  rw [← eq]
  apply le_trans _ (sum_tail ell ell_pos (fun _ => log_increment) hy n)
  apply power_cover ell w n 1
  · exact fun p hp => ⟨lt_of_le_of_lt (show 1 ≤ Y from hy) (mem_Ioc.mp hp).1,ell_pos p⟩
  intro m hm nz
  have composite : ¬m.Prime := by
    intro hp
    apply nz
    rw [show w m = retained Y m - onPrimes Y m from rfl, onPrimes_eq Y m hp, sub_self]
  have co : m.Coprime Y.factorial := by
    by_contra bad
    apply nz
    simp [w, onPrimes_zero Y m composite, retained, coefficient, bad]
  have val : w m = vonMangoldt m / m := by
    unfold w
    rw [onPrimes_zero Y m composite, sub_zero, retained, coefficient, ite_eq_left co]
  have ne : vonMangoldt m ≠ 0 := by
    intro e
    apply nz
    rw [val, e, zero_div]
  obtain ⟨p,pm,d,dm,hp,dp,pow⟩ := power_representation ne
  have gt : Y < p := by
    have hc : p.Coprime Y.factorial := co.of_dvd_left (pow ▸ dvd_pow_self p dp.ne')
    rwa [hp.coprime_iff_not_dvd, hp.dvd_factorial, not_le] at hc
  have big : d ≠ 1 := by
    intro e
    rw [e, pow_one] at pow
    exact composite (pow ▸ hp)
  have md := (mem_Icc.mp hm).2
  have ex : 1 + (d-2) + 1 = d := by omega
  refine ⟨p, mem_Ioc.mpr ⟨gt,pm.trans md⟩, d-2, by omega, by rw [ex,pow], ?_⟩
  rw [val, ex, ← pow, vonMangoldt_apply_pow dp.ne', vonMangoldt_apply_prime hp, Nat.cast_pow]
  rfl

theorem prime_factors : primesOnly = factors ell (primePart ell) := by
  funext n
  unfold primesOnly primeTerms factors
  change primePart (fun p => ell p * ell p) n + _ = primePart ell n * ell n + _
  by_cases hp : n.Prime <;> simp [primePart, hp, ell]

theorem classCount_le (k : ℕ) : classCount k ≤ step k := by
  have bound := Fintype.card_le_of_injective (fun a : GroupAt k => a.val)
    (fun _ _ h => Units.ext h)
  rw [ZMod.card] at bound
  unfold classCount
  exact_mod_cast bound

theorem power_estimate {k Y : ℕ} (large : step k ≤ Y) {A : ℝ} (size : ell Y ≤ A * logStep k)
    (a : GroupAt k) (n : ℕ) :
    |classCount k * harmonic Y n a primesOnly - classCount k * harmonic Y n a twoFactors| ≤
      (31*A + 62) * logStep k * Real.log n := by
  have hy : 0 < Y := (Nat.zero_lt_of_lt (step_large k)).trans_le large
  have cp : 0 ≤ classCount k := Nat.cast_nonneg _
  have bound : classCount k * ((ell Y + 2) / Y) ≤ (A + 2) * logStep k := by
    have yp : 0 < (Y : ℝ) := by exact_mod_cast hy
    have le : classCount k ≤ (Y:ℝ) := (classCount_le k).trans (by exact_mod_cast large)
    apply (mul_le_mul_of_nonneg_right le
      (div_nonneg (add_nonneg (ell_pos Y) (by norm_num)) yp.le)).trans
    rw [mul_div_cancel₀ _ yp.ne']
    linarith only [size, logStep_one k]
  have compare := harmonic_error a Y n (f := primePart ell) (g := fun n => vonMangoldt n)
    ell_inc ell_pos (fun m => (onPrimes_bounds Y m).1) (fun m => (onPrimes_bounds Y m).2)
  rw [← mul_sub, abs_mul, abs_of_nonneg cp, prime_factors]
  apply (mul_le_mul_of_nonneg_left compare cp).trans
  change classCount k * ((partialSum (retained Y) n - partialSum (onPrimes Y) n) *
    (ell n + 2 * partialSum (retained Y) n)) ≤ _
  rw [← mul_assoc]
  have pos : 0 ≤ ell n + 2 * partialSum (retained Y) n :=
    add_nonneg (ell_pos _) (mul_nonneg (by norm_num) (sum_nonneg fun m _ => retained_pos Y m))
  have ok := (mul_le_mul_of_nonneg_left (proper_cover hy n) cp).trans bound
  have good : 0 ≤ (A + 2) * logStep k := by linarith only [size, ell_pos Y, logStep_one k]
  have top : ell n + 2 * partialSum (retained Y) n ≤ 31 * ell n :=
    by linarith only [retained_size Y n]
  apply (mul_le_mul ok top pos good).trans
  unfold ell
  exact le_of_eq (by ring)

end Andreev.Tower
end
