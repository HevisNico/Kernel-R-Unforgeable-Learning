module

public import ExposureExplicit
public import ArithWeilSimplePole

/-! The sharp finite criterion and the optimal length for any prescribed surjective projection of inversion. -/
@[expose] public section
noncomputable section
namespace Exposure.Weil
open Finset
open scoped BigOperators Classical


open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n k r C : ℕ} {ε : ℝ}

theorem explicit_criterion (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hl : 40 ≤ Nat.clog 2 n) (hk : 2 ≤ k) (hc : 256*k^2*Nat.clog 2 n ≤ n)
    (hr : r ≤ k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hs : 96*labels k*2^r ≤ (2:ℝ)^k*ε^2) :
    Secure (n-k) (inverse B P) ε :=
  Exposure.explicit_criterion (Arithmetic.Weil.simple_pole_bound E) B hp hq hl hk hc hr he he' hs

theorem explicit_optimal (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hl : 40 ≤ Nat.clog 2 n) (hk : 2 ≤ k) (hc : 256*k^2*Nat.clog 2 n ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1) (hC : 480 ≤ 2^C*ε^2)
    (hr : r+loss k+C ≤ k) : Secure (n-k) (inverse B P) ε :=
  Exposure.explicit_optimal (Arithmetic.Weil.simple_pole_bound E) B hp hq hl hk hc he he' hC hr

theorem inverse_length (he : 0 < ε) (he' : ε < 1) :
    ∃ C : ℕ, ∀ {n k : ℕ} (B : (Fin n → F) ≃ₗ[F] E)
      (P : E →ₗ[F] (Fin (k-loss k-C) → F)), 40 ≤ Nat.clog 2 n →
      2*C+2 ≤ k → 256*k^2*Nat.clog 2 n ≤ n → Function.Surjective P →
      Secure (n-k) (inverse B P) ε := by
  obtain ⟨C,hC⟩ := Exposure.inverse_length (E := E) he he'
  exact ⟨C,fun B P => hC B P (Arithmetic.Weil.simple_pole_bound E)⟩

end Exposure.Weil
