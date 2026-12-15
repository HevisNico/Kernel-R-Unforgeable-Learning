module

public import ExposureRange

/-! Projected inversion at the unrestricted optimum up to an additive
constant. The estimate is uniform in both the basis and the output map. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n k r C : ℕ} {ε : ℝ}

theorem explicit_criterion (hw : SimplePoleBound E) (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hl : 40 ≤ Nat.clog 2 n) (hk : 2 ≤ k) (hc : 256*k^2*Nat.clog 2 n ≤ n)
    (hr : r ≤ k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hs : 96*labels k*2^r ≤ (2:ℝ)^k*ε^2) :
    Secure (n-k) (inverse B P) ε := by
  obtain ⟨e,t,hn,hK,ht,ht',h₀,h₁,h₂,h₃⟩ := range_parameters rfl hl hk hc hr
  have hm : (labels k:ℝ)*2^r ≤ 2^k := by
    have hu := mul_le_of_le_one_right (show (0:ℝ) ≤ 2^k by positivity)
      (show ε^2 ≤ 1 by nlinarith)
    linarith [show (0:ℝ) ≤ (labels k:ℝ)*2^r by positivity]
  exact sharp_inverse hw B hp hq hn hK ht ht' h₀
    (Nat.le_pow_clog (by decide) _) h₁ (labels_bounds k).1 h₂ h₃
    (by exact_mod_cast hm) he hs

theorem explicit_optimal (hw : SimplePoleBound E) (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hl : 40 ≤ Nat.clog 2 n) (hk : 2 ≤ k) (hc : 256*k^2*Nat.clog 2 n ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1) (hC : 480 ≤ 2^C*ε^2)
    (hr : r+loss k+C ≤ k) : Secure (n-k) (inverse B P) ε := by
  apply explicit_criterion hw B hp hq hl hk hc (by omega) he.le he'
  have hg : (labels k:ℝ) ≤ 5*2^loss k := by exact_mod_cast labels_small hk
  calc
    _ ≤ 96*(5*2^loss k)*2^r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) (by positivity)
    _ = (2:ℝ)^(r+loss k)*480 := by rw [pow_add]; ring
    _ ≤ 2^(r+loss k)*(2^C*ε^2) := mul_le_mul_of_nonneg_left hC (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (sq_nonneg _)

/-- The output map may be chosen in advance at the advertised length. -/
theorem inverse_length (he : 0 < ε) (he' : ε < 1) :
    ∃ C : ℕ, ∀ {n k : ℕ} (B : (Fin n → F) ≃ₗ[F] E)
      (P : E →ₗ[F] (Fin (k-loss k-C) → F)), SimplePoleBound E → 40 ≤ Nat.clog 2 n →
      2*C+2 ≤ k → 256*k^2*Nat.clog 2 n ≤ n → Function.Surjective P →
      Secure (n-k) (inverse B P) ε := by
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt (480/ε^2) (show (1:ℝ) < 2 by norm_num)
  refine ⟨C,?_⟩
  intro n k B P hw hl hk hc hp
  have hh := loss_small (show 2 ≤ k by omega)
  exact explicit_optimal hw B hp (r := k-loss k-C)
    (by rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]) hl (by omega) hc he he'.le
    ((div_lt_iff₀ (by positivity)).mp hC).le (by omega)

end Exposure
