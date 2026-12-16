module

public import ExposureAdaptive

/-! Take the moment root before summing over candidates. The bound also
applies to a single leaf per direction, with e equal to zero. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {m Q t : ℕ} {a D ε x : ℝ}

theorem extract (ht : 0 < t) (hQ : 0 < Q) (hD : 0 ≤ D) (he : 0 ≤ ε)
    (hc : 12*D*t*Q ≤ (2:ℝ)^m * ε^2)
    (hx : ((2:ℝ)^m*x)^(2*t) ≤ D^t * (12*t*mean (2^m) Q)^t) :
    |x| ≤ ε/Q := by
  let M := (2:ℝ)^m
  have hq : (0:ℝ) < Q := by positivity
  have hm : 0 < M := by unfold M; positivity
  rw [pow_mul,← mul_pow] at hx
  have h₁ : (M*x)^2 ≤ D * (12*t*mean (2^m) Q) :=
    le_of_not_gt fun h => hx.not_gt (pow_lt_pow_left₀ h (by unfold mean; positivity) ht.ne')
  have h₂ : (M*x)^2 ≤ (M*(ε/Q))^2 := by
    refine h₁.trans ?_
    unfold mean
    rw [Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_inv]
    change D * (12*t*(M/Q)) ≤ (M*(ε/Q))^2
    field_simp
    unfold M
    linarith
  have h₃ : |M*x| ≤ M*(ε/Q) := by
    nlinarith only [h₂,sq_abs (M*x),show 0 ≤ M*(ε/Q) by positivity]
  rw [abs_mul,abs_of_pos hm] at h₃
  exact le_of_mul_le_mul_left h₃ hm

theorem discrepancy_budget (hm : 0 < Q) (h : ((2:ℝ)^m * Q)^t * a ≤ 1) :
    (2:ℝ)^(m*(2*t))*a ≤ mean (2^m) Q ^ t := by
  unfold mean
  rw [Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_inv,div_pow,le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ ((2:ℝ)^m)^t by positivity)
  rw [mul_one,mul_pow] at he
  rw [pow_mul,pow_mul,← pow_mul,← pow_mul,mul_comm 2 t,pow_mul]
  convert he using 1
  ring

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [AddCommGroup V]
  [Module F V] {k d e : ℕ} {f : Bits I → V}

theorem adaptive_bound (hi : Fintype.card I = k+e+d)
    (hs : ∀ s : Finset I, s.card = k+e → Sparse (table f s) (2*t) a)
    (ha : 0 ≤ a) (ht : 0 < t) (hm : (t:ℝ)*Fintype.card V ≤ 2^(k+e))
    (hb : ((2:ℝ)^(k+e)*Fintype.card V)^t*a ≤ 1)
    (hD : 0 ≤ D) (hd : (alternatives (Fintype.card I) k e:ℝ) ≤ D^t)
    (he : 0 ≤ ε) (hc : 12*D*t*Fintype.card V ≤ (2:ℝ)^(k+e)*ε^2) :
    Secure (d+e) f ε := by
  have hQ := Fintype.card_pos (α := V)
  have he' : (Fintype.card V:ℝ)*(ε/Fintype.card V) = ε := mul_div_cancel₀ _ (by positivity)
  have hz : (t:ℝ) ≤ mean (2^(k+e)) (Fintype.card V) := by
    rwa [mean,Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  suffices hh : Secure (d+e) f (Fintype.card V*(ε/Fintype.card V)) by rwa [he'] at hh
  apply by_symbol
  intro y b h
  have hh := adaptive_moment hi hs ha ht hz (discrepancy_budget hQ hb) y h
  have hr := extract ht hQ hD he hc
    (hh.trans (mul_le_mul_of_nonneg_right hd (by unfold mean; positivity)))
  convert hr using 4

end Exposure
