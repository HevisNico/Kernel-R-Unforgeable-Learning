module

public import ExposureActualSize
public import ArithWeilSimplePole
public import ExposureResidualTime

/-! Residual size and randomized time at the original finite thresholds. -/
@[expose] public section
noncomputable section
namespace Exposure.Weil
open Finset
open scoped BigOperators Classical


section
open Arithmetic
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E]
  {m e s : ℕ} {ρ η : ℝ}

theorem actual_size (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0)
    {S : Bits I → Finset I} (hs : ∀ x, (S x).card = m+e)
    (ht : ∀ x y, agrees (S x) x y → S y = S x)
    (L : Bits I → Layout m e) (hL : ∀ x, L x ∈ layouts m e)
    (hfix : ∀ x y, agrees (S x) x y → L y = L x)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hm : 2 ≤ m) (hz : 1 ≤ s) (hu : s ≤ 2^m)
    (hb : 40*(m:ℝ)*s ≤ 2^m*ρ^2) :
    prob (fun x => predictable s ρ (actualRow (inverse B χ) (S x) (hs x) (L x) x)) ≤
      η + (Fintype.card I).choose (m+e) *
        (2^(m+e)*suffixCost m e η (rate m ρ) + delta (Fintype.card E) 2 (2^(m+e))) :=
  Exposure.actual_size (Arithmetic.Weil.simple_pole_bound E) B hχ hs ht L hL hfix hρ hη hm hz hu hb

end

section
open Arithmetic ProbeBounds.Time
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {S T k d b t : ℕ} {ε : ℝ}

theorem residual_time (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) (U : Bits I → Finset I) (hU : ∀ x, (U x).card = d)
    (ht : 0 < t) (he : 0 < ε) (he' : ε ≤ 1/(2:ℝ)^saving k b)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ d)
    (hq : Fintype.card Q ≤ 2^S) (hT : T ≤ k*d)
    (hb : b = d/2^shiftBits k)
    (P : ∀ x, Ω → Program ↥(U x) F Q) (out : Bits I → Ω → Q → ℝ)
    (unit : ∀ x c q, |out x c q| ≤ 1)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    prob (fun x => Arithmetic.error k b <
      |∑ c, μ c * 𝔼 v, sign (live (inverse B χ) (U x) x v) * out x c ((P x c).state v T)|) ≤
      (Fintype.card I).choose d *
        fourthCost (2^d) t (beta (Fintype.card E) (32*t)) ε :=
  Exposure.residual_time (Arithmetic.Weil.simple_pole_bound E) B hχ U hU ht he he' hk hS hn hq hT hb P out unit μ hu hμ

end

end Exposure.Weil
