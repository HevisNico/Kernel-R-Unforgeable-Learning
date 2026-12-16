module

public import ExposureInverseRates
public import ArithWeilSimplePole
public import ExposureSeparation

/-! Small and large regimes and separation for one prescribed map with the sharp character estimate. -/
@[expose] public section
noncomputable section
namespace Exposure.Weil
open Finset
open scoped BigOperators Classical


section
open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n k r d e t g b a : ℕ}

theorem small_inverse (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hk : k+e ≤ n) (hr : r ≤ k) (hl : 2 ≤ k) (hn : n ≤ 2^(2*(k+e)+2))
    (hm : 2*(a+r*2^(k+e)+(k+e+2)) ≤ n) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 2) :
    (3*2^r + 4*(k+2:ℝ)^3 ≤ 2^k*ε^2 →
      Transcript (n-k) (inverse B P) (ε+1/2^(k+e)+n.choose (k+e)/2^a)) ∧
    (2^r * (3+4*(k+2:ℝ)^3) ≤ 2^k*ε^2 →
      Secure (n-k) (inverse B P) (ε+1/2^(k+e)+2^r*n.choose (k+e)/2^a)) :=
  Exposure.small_inverse (Arithmetic.Weil.simple_pole_bound E) B hp hq hk hr hl hn hm he he'

theorem large_inverse (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hn : 80 ≤ n) (hk : k ≤ n) (hr : r ≤ k) (ht : 0 < t) (ht' : t ≤ n)
    (hc : 8*(k*t) ≤ n) (hd : n ≤ k*2^d) (hg : 2*(k+2) ≤ 2^g)
    (hu : (d+2)*k+g ≤ b*t) (hv : 12*t ≤ 2^e) (hs : b+e+r+2*a ≤ k) :
    Secure (n-k) (inverse B P) (1/2^a) :=
  Exposure.large_inverse (Arithmetic.Weil.simple_pole_bound E) B hp hq hn hk hr ht ht' hc hd hg hu hv hs

end

section
open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n k r d j g h a w : ℕ}

theorem separated (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hk : k ≤ n) (hr : r ≤ k) (hd : n ≤ k*2^d) (hj : 0 < j) (hg : 2*j ≤ 2^g)
    (h₁ : w+(d+2)*k+(5*g+2)*j ≤ r*j)
    (h₂ : 2*(w+(d+2)*k+k*(2*j)+(g+3)) ≤ n)
    (hh : h ≤ n-k) (hl : (h-1)*2^a < k+h) (ho : 0 < h) :
    Transcript (n-k) (inverse B P) (Real.sqrt ((2:ℝ)^r/(2*2^k)) + 2/2^w) ∧
    ∃ b : V → Test (Fin n), (∀ y, Reads (Fin n) (n-k) (b y)) ∧
      (∀ x, b (inverse B P x) x = true) ∧ 1 - budget k h a (2^r) ≤ gap (inverse B P) b :=
  Exposure.separated (Arithmetic.Weil.simple_pole_bound E) B hp hq hk hr hd hj hg h₁ h₂ hh hl ho

end

end Exposure.Weil
