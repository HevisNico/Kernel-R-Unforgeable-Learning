module

public import SixFifthsEnergy
public import SixFifthsFejer
public import SixFifthsDefs

/-! The quantity (9) for test L. The frequencies `0 < |h| < H` are grouped by
their valuation `v`; the square root of (9) is at most the sum of the `L²`
norms of the groups (Minkowski), each group is expanded into the cross terms
of `SixFifthsEnergy`, and the bound (19) of `SixFifthsTestL` applies to each
group. -/
@[expose] public section
noncomputable section
namespace SixFifths.Lattice
open Finset hiding val
open MiddleBit
open scoped BigOperators ComplexConjugate

/-! ### Minkowski: the square root of (9) splits over the groups -/

/-- Cauchy–Schwarz for averages: the `L²` norm of a sum of two functions. -/
theorem sqrt_expect_add_le {Ω : Type*} (Ωs : Finset Ω) (f g : Ω → ℂ) :
    Real.sqrt (𝔼 ω ∈ Ωs, ‖f ω + g ω‖^2) ≤
      Real.sqrt (𝔼 ω ∈ Ωs, ‖f ω‖^2) + Real.sqrt (𝔼 ω ∈ Ωs, ‖g ω‖^2) := by
  set A := 𝔼 ω ∈ Ωs, ‖f ω‖^2 with hA
  set B := 𝔼 ω ∈ Ωs, ‖g ω‖^2 with hB
  have hA0 : 0 ≤ A := expect_nonneg fun ω _ => sq_nonneg _
  have hB0 : 0 ≤ B := expect_nonneg fun ω _ => sq_nonneg _
  set C := 𝔼 ω ∈ Ωs, ‖f ω‖ * ‖g ω‖ with hC
  have hC0 : 0 ≤ C := expect_nonneg fun ω _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCS : C^2 ≤ A * B := by
    rw [hC, hA, hB]
    exact expect_mul_sq_le_sq_mul_sq Ωs (fun ω => ‖f ω‖) (fun ω => ‖g ω‖)
  have hCsqrt : C ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA0, show C = Real.sqrt (C^2) from (Real.sqrt_sq hC0).symm]
    exact Real.sqrt_le_sqrt hCS
  have hexp : 𝔼 ω ∈ Ωs, ‖f ω + g ω‖^2 ≤ A + 2 * C + B := by
    have : 𝔼 ω ∈ Ωs, ‖f ω + g ω‖^2 ≤ 𝔼 ω ∈ Ωs, (‖f ω‖^2 + 2 * (‖f ω‖ * ‖g ω‖) + ‖g ω‖^2) := by
      refine expect_le_expect fun ω _ => ?_
      have h := norm_add_le (f ω) (g ω)
      have h0 : 0 ≤ ‖f ω‖ + ‖g ω‖ := by positivity
      nlinarith [norm_nonneg (f ω + g ω)]
    refine this.trans ?_
    rw [expect_add_distrib, expect_add_distrib, ← mul_expect]
  refine (Real.sqrt_le_sqrt hexp).trans ?_
  have hsq : A + 2 * C + B ≤ (Real.sqrt A + Real.sqrt B)^2 := by
    have h1 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
    have h2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
    nlinarith
  refine (Real.sqrt_le_sqrt hsq).trans ?_
  rw [Real.sqrt_sq (by positivity)]

/-- **Minkowski over the groups.** -/
theorem sqrt_expect_sum_le {Ω : Type*} (Ωs : Finset Ω) (V : ℕ) (f : ℕ → Ω → ℂ) :
    Real.sqrt (𝔼 ω ∈ Ωs, ‖∑ v ∈ range V, f v ω‖^2) ≤
      ∑ v ∈ range V, Real.sqrt (𝔼 ω ∈ Ωs, ‖f v ω‖^2) := by
  induction V with
  | zero => simp
  | succ V ih =>
    have hrw : ∀ ω, ∑ v ∈ range (V+1), f v ω = (∑ v ∈ range V, f v ω) + f V ω :=
      fun ω => sum_range_succ _ _
    rw [expect_congr rfl (fun ω _ => by rw [hrw ω]), sum_range_succ]
    refine (sqrt_expect_add_le Ωs (fun ω => ∑ v ∈ range V, f v ω) (f V)).trans ?_
    exact add_le_add ih (le_refl _)

/-- The interface hypothesis `MinkowskiSplit` of `SixFifthsEnergy` holds for
the decomposition of an average of squared moduli into groups. -/
theorem minkowskiSplit_of_sum {Ω : Type*} (Ωs : Finset Ω) (V : ℕ) (f : ℕ → Ω → ℂ) :
    MinkowskiSplit (𝔼 ω ∈ Ωs, ‖∑ v ∈ range V, f v ω‖^2)
      (fun v => 𝔼 ω ∈ Ωs, ‖f v ω‖^2) V := sqrt_expect_sum_le Ωs V f

/-! ### The character of the Fejér expansion is the standard one -/

theorem psi_e {n : ℕ} (j : ℤ) : ψ n ((j : ZMod (2^n))) = e ((j : ℝ) / 2^n) := by
  rw [ZMod.stdAddChar_coe, e]
  congr 1
  push_cast
  ring

/-- The phase of the Fejér expansion in terms of the standard character. -/
theorem e_val (n : ℕ) (h : ℤ) (x : G n) :
    e ((h : ℝ) * (x.val : ℝ) / 2^n) = ψ n ((h : ZMod (2^n)) * x) := by
  have hx : (h : ZMod (2^n)) * x = ((h * (x.val : ℤ) : ℤ) : ZMod (2^n)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hx, psi_e]
  congr 1
  push_cast
  ring

end SixFifths.Lattice
