module

public import ArithMixed
public import ArithWeilMixedBound
public import ArithResidueBound
public import ArithResidueLower

/-! Fourier restriction and the nonzero-residue time bound from the sharp mixed sum. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


section
open Exposure
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

theorem restricted_sum [Nonempty J] {s : Finset (ZMod p)} {L : ℝ}
    (hs : Expansion s L) {c : J → ZMod p} (hc : Function.Injective c) :
    |∑ x ∈ s, factors c x| ≤ L*((Fintype.card J:ℝ)*Real.sqrt p) :=
  Arithmetic.restricted_sum (mixed_bound p) hs hc

end

section
open Exposure
open ProbeBounds.Time
variable {n d p S T k : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem residue_bound (hp : 2^(16*d) < p)
    (hupp : p ≤ 2^(17*d)) (hlow : k*2^(16*d) ≤ p)
    (P : Ω → Program (Fin n) F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ 16*d)
    (hd : Fintype.card Q ≤ 2^S) (ht : T ≤ k*(16*d))
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |(∑ i ∈ (range p).erase 0, residueScore p T P out μ i)/(p-1:ℝ)| ≤ 38/k :=
  Arithmetic.residue_bound (mixed_bound p) hp hupp hlow P out unit hk hS hn hd ht μ hu hμ

end

section
open Exposure
open ProbeBounds.Time
variable {n p S T : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem residue_lower (hp : 2^n < p) (hp' : p < 2^(n+1))
    (P : Ω → Program (Fin (n+1)) F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 130 ≤ multiplier n S) (hS : 0 < S) (hd : Fintype.card Q ≤ 2^S)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 38/((multiplier n S - 1 : ℕ):ℝ) <
      |(∑ i ∈ (range p).erase 0, residueScore p T P out μ i)/(p-1:ℝ)|) :
    n * Nat.log 2 (n/S) < 280*T :=
  Arithmetic.residue_lower (mixed_bound p) hp hp' P out unit hk hS hd μ hu hμ ha

end

end Arithmetic.Weil
