module

public import AndreevTowerDivisors
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! # The second logarithmic identity on rough integers

Pointwise multiplication by log is a derivation for Dirichlet convolution.
Möbius inversion gives the two-factor identity. Restricting to integers
coprime to Y! commutes with the decomposition into divisor pairs.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset ArithmeticFunction

theorem log_rule (f g : ArithmeticFunction ℝ) :
    (f*g).pmul log = f.pmul log * g + f * g.pmul log := by
  ext n
  rw [pmul_apply, mul_apply, ArithmeticFunction.add_apply, mul_apply, mul_apply, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have eq := (Nat.mem_divisorsAntidiagonal.mp hz).1
  obtain ⟨hl,hr⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
  rw [pmul_apply, pmul_apply, log_apply, ← eq, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hl) (Nat.cast_ne_zero.mpr hr), log_apply, log_apply]
  ring

theorem second_identity :
    (moebius : ArithmeticFunction ℝ) * log.pmul log =
      vonMangoldt.pmul log + vonMangoldt * vonMangoldt := by
  calc
    _ = (vonMangoldt * (zeta : ArithmeticFunction ℝ)).pmul log * moebius := by
      rw [vonMangoldt_mul_zeta, mul_comm]
    _ = _ := by
      rw [log_rule, zeta_pmul, add_mul, mul_assoc, coe_zeta_mul_coe_moebius,
        mul_one, mul_assoc, log_mul_moebius_eq_vonMangoldt]

def twoFactors (n : ℕ) :=
  vonMangoldt n * Real.log n +
    ∑ z ∈ n.divisorsAntidiagonal, vonMangoldt z.1 * vonMangoldt z.2

theorem divisor_identity (n : ℕ) :
    twoFactors n = ∑ z ∈ n.divisorsAntidiagonal, (moebius z.1 : ℝ) * (Real.log z.2)^2 := by
  have key := congrArg (fun f : ArithmeticFunction ℝ => f n) second_identity
  simp only [ArithmeticFunction.add_apply, pmul_apply, mul_apply, log_apply, intCoe_apply] at key
  simpa only [twoFactors, sq] using key.symm

def logarithmicSum {k : ℕ} (Y X : ℕ) (a : GroupAt k) :=
  harmonic Y X a (fun n => (Real.log n)^2)

theorem rough_identity {k : ℕ} (Y X : ℕ) (a : GroupAt k) :
    harmonic Y X a twoFactors =
      ∑ x : GroupAt k, ∑ d ∈ progression X x,
        coefficient Y (fun m => (moebius m : ℝ)) d * logarithmicSum Y (X/d) (a/x) := by
  rw [funext divisor_identity]
  exact harmonic_conv Y X a (fun m => (moebius m : ℝ)) (fun n => (Real.log n)^2)

end Andreev.Tower
end
