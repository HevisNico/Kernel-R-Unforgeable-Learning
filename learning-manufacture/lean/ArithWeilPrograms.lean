module

public import ArithTrialInverse
public import ArithWeilSimplePole
public import ArithTrialResidue
public import ArithWeilMixedBound
public import ArithEpochInverseLower
public import ArithInverseSupport

/-! Sharp inversion and residue lower bounds for interleaved questions, adaptive epochs and limited nondeterministic support. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


section
open Exposure
open Arithmetic.Interleaved
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {a T T₀ S M : ℕ}

theorem interleaved_inverse (B : (I → F) ≃ₗ[F] E) {χ : Mask E} (hχ : χ ≠ 0)
    (D : Ω → Interleaved I Q) (out : Ω → Q × Tape Q T a → ℝ)
    (unit : ∀ c s, |out c s| ≤ 1) (hS : 0 < Interleaved.budget (Fintype.card I) S a)
    (hM : M = multiplier (Fintype.card I) (Interleaved.budget (Fintype.card I) S a)) (hm : 130 ≤ M)
    (hq : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).paid a T x ≤ T₀)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 17/((M-1 : ℕ):ℝ) <
      |∑ c, μ c * 𝔼 x, sign (χ (B x)⁻¹) * out c ((D c).run a T x)|) :
    Fintype.card I * Nat.log 2 (Fintype.card I/Interleaved.budget (Fintype.card I) S a) < 280*T₀ :=
  Arithmetic.Interleaved.inverse_lower (simple_pole_bound E) B hχ D out unit hS hM hm hq ht μ hu hμ ha

end

section
open Exposure
open Arithmetic.Interleaved
variable {n p S T T₀ M a : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem interleaved_residue (hp : 2^n < p) (hp' : p < 2^(n+1))
    (D : Ω → Interleaved (Fin (n+1)) Q) (out : Ω → Q × Tape Q T a → ℝ)
    (unit : ∀ c q, |out c q| ≤ 1) (hS : 0 < Interleaved.budget n S a)
    (hM : M = multiplier n (Interleaved.budget n S a)) (hm : 130 ≤ M)
    (hd : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).paid a T x ≤ T₀)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 38/((M-1 : ℕ):ℝ) < |(∑ i ∈ (range p).erase 0, score D out p μ i)/(p-1:ℝ)|) :
    n * Nat.log 2 (n/Interleaved.budget n S a) < 280*T₀ :=
  Arithmetic.Interleaved.residue_lower (mixed_bound p) hp hp' D out unit hS hM hm hd ht μ hu hμ ha

end

section
open Exposure
open Arithmetic.Epochs
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {e T S k U : ℕ}

theorem epoch_inverse {χ : Mask E} (hχ : χ ≠ 0)
    (D : Ω → Epochs I E Q e T) (out : Ω → History Q e T → ℝ)
    (unit : ∀ c y, |out c y| ≤ 1) (he : 0 < e)
    (hs : 0 < S) (hk : k = parameter e (Fintype.card I) S) (hl : threshold e ≤ k)
    (hq : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).elapsed x ≤ U)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : e*(17/(k:ℝ)) <
      |∑ c, μ c * 𝔼 x, sign (χ x⁻¹) * out c ((D c).run x)|) :
    Fintype.card I * Nat.log 2 (Fintype.card I/S) < 2*Epochs.slope e*U :=
  Arithmetic.Epochs.inverse_lower (simple_pole_bound E) hχ D out unit he hs hk hl hq ht μ hu hμ ha

end

section
open Exposure
open ProbeBounds
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E]
  {S T l k m b : ℕ} {δ : ℝ} {f : (I → F) → ℝ}

theorem inverse_support (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) (D : Recognizes (fun x => sign (χ (B x)⁻¹)) S T l)
    (hk : 129 ≤ multiplier (Fintype.card I) (S+1+4*l)) :
    Fintype.card I * Nat.log 2 (Fintype.card I/(S+1+4*l)) < 140*T :=
  Arithmetic.inverse_support (simple_pole_bound E) B hχ D hk

end

end Arithmetic.Weil
