module

public import ArithWeilConjugates

/-! Descent from a rough uniform estimate over all extensions.
The only loss in the final bound is the degree of the finite
coefficient polynomial. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K : Type} [Field K] [Fintype K] {N n : ℕ} {P Q f g : K[X]}

def Uniform (w : K[X] → ℂ) (B : ℝ) :=
  ∀ (L : Type) [Field L] [Fintype L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
    ‖∑ x : L, w (orbitPoly K x)‖ ≤ B * Real.sqrt (Fintype.card L)

theorem descend {w : K[X] → ℂ} {B : ℝ} (hw : Multiplicative w) (h₀ : w 1 = 1)
    (hn : ∀ i, N < i → totals w i = 0) (hu : Uniform w B) :
    ‖∑ x : K, w (X-C x)‖ ≤ (N:ℝ) * Real.sqrt (Fintype.card K) := by
  have he : moment w 1 = ∑ x : K, w (X-C x) := by
    simpa [orbitPoly,minpoly.eq_X_sub_C'] using (moment_extension (L := K) w)
  rw [← he]
  refine sharp (totals_zero h₀) hn (recurrence hw) (by positivity) (C := B) ?_
  intro n
  obtain ⟨p,hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let L := FiniteField.Extension K p (n+1)
  let : Fintype L := Fintype.ofFinite _
  have hd : Module.finrank K L = n+1 := FiniteField.finrank_extension _ _ _
  have hc : Fintype.card L = Fintype.card K ^ (n+1) := by
    rw [Module.card_eq_pow_finrank (K := K),hd]
  have hs := hu L
  have ht : Real.sqrt ((Fintype.card K:ℝ)^(n+1)) = Real.sqrt (Fintype.card K)^(n+1) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),← pow_mul,
      mul_comm (n+1) 2,pow_mul,Real.sq_sqrt (by positivity)]
  rw [hc,Nat.cast_pow,ht] at hs
  rw [← hd,moment_extension]
  rwa [hd]

end Arithmetic.Weil
