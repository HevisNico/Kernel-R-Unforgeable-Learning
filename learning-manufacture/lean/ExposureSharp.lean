module

public import ArithDecay

/-! The candidate-first bound for any projected inverse. Its exponent budget
includes the number of directions before the moment root is taken. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n k r d e t g : ℕ} {D ε : ℝ}

theorem field_size (B : (Fin n → F) ≃ₗ[F] E) : Fintype.card E = 2^n := by
  rw [← Fintype.card_congr B.toEquiv,Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem projected_bound (hw : SimplePoleBound E) (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hn : 80 ≤ n) (hk : k+e ≤ n) (ht : 0 < t) (ht' : t ≤ n)
    (hm : t*2^r ≤ 2^(k+e)) (hc : 4*((k+e+r)*t) ≤ n)
    (hD : 0 ≤ D) (hd : (alternatives n k e:ℝ) ≤ D^t)
    (he : 0 ≤ ε) (hs : 12*D*t*2^r ≤ (2:ℝ)^(k+e)*ε^2) :
    Secure (n-k) (inverse B P) ε := by
  have hb (s : Finset (Fin n)) : Sparse (table (inverse B P) s) (2*t) (beta (2^n) (2*t)) := by
    intro L hL hs
    have hu := table_parity hw B hp s L hL
    rw [field_size B] at hu
    exact hu.trans (beta_mono hs)
  rw [show n-k = n-(k+e)+e by omega]
  refine adaptive_bound (k := k) (t := t) (by rw [Fintype.card_fin]; omega)
    (fun s _ => hb s) (beta_pos (by positivity) (by omega)) ht ?_ ?_ hD ?_ he ?_
  · rw [hq]; exact_mod_cast hm
  · rw [hq,Nat.cast_pow,Nat.cast_ofNat,← pow_add]; exact moment_error hn ht' hc
  · rwa [Fintype.card_fin]
  rwa [hq,Nat.cast_pow,Nat.cast_ofNat]

theorem count_choices (hn : n ≤ 2^d) (hd : (k+e)*d ≤ t)
    (hg : 2*(k+2) ≤ 2^g) (hl : g*2^e ≤ 2*t) :
    (alternatives n k e:ℝ) ≤ 8^t := by
  have h₁ : n.choose (k+e) ≤ 2^t :=
    (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hn _).trans (by
      rw [← pow_mul,mul_comm d]; exact Nat.pow_le_pow_right (by decide) hd))
  have h₂ : (2*(k+2))^(2^e) ≤ 2^(2*t) := (Nat.pow_le_pow_left hg _).trans (by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hl)
  have he : alternatives n k e ≤ 8^t := by
    refine (Nat.mul_le_mul h₁ h₂).trans_eq ?_
    rw [← pow_add,show t+2*t = 3*t by omega,pow_mul]
    rfl
  exact_mod_cast he

theorem sharp_inverse (hw : SimplePoleBound E) (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hn : 80 ≤ n) (hk : k+e ≤ n) (ht : 0 < t) (ht' : t ≤ n)
    (hc : 4*((k+e+r)*t) ≤ n) (h₁ : n ≤ 2^d) (h₂ : (k+e)*d ≤ t)
    (hg : 2*(k+2) ≤ 2^g) (hl : t ≤ g*2^e) (hu : g*2^e ≤ 2*t)
    (hm : g*2^r ≤ 2^k) (he : 0 ≤ ε) (hs : 96*g*2^r ≤ (2:ℝ)^k*ε^2) :
    Secure (n-k) (inverse B P) ε := by
  have hq' : t*2^r ≤ 2^(k+e) := by
    rw [pow_add]
    refine (Nat.mul_le_mul_right _ hl).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hm
  refine projected_bound hw B hp hq hn hk ht ht' hq' hc (by norm_num)
    (count_choices h₁ h₂ hg hu) he ?_
  have hl' : (t:ℝ) ≤ g*2^e := by exact_mod_cast hl
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right hl' (show (0:ℝ) ≤ 2^r by positivity),
    mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ 2^e by positivity)]

end Exposure
