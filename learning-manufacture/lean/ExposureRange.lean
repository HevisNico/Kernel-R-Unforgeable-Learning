module

public import ExposureSharp

/-! The range k ≤ sqrt(n / ceil(log₂ n)) / 16, written with integers.
The suffix length is chosen by minimality, avoiding rounded real logarithms. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {n k t d g r : ℕ}

theorem dyadic_suffix (hg : 0 < g) (ht : g ≤ t) (hd : t ≤ 2^(2*d)) :
    ∃ e ≤ 2*d, t ≤ g*2^e ∧ g*2^e ≤ 2*t := by
  have he : ∃ e, t ≤ g*2^e :=
    ⟨2*d,hd.trans (Nat.le_mul_of_pos_left _ hg)⟩
  let e := Nat.find he
  have hl : t ≤ g*2^e := Nat.find_spec he
  have hu : e ≤ 2*d := Nat.find_min' he (hd.trans (Nat.le_mul_of_pos_left _ hg))
  refine ⟨e,hu,hl,?_⟩
  by_cases h : e = 0
  · rw [h,pow_zero,mul_one]; omega
  have hh : ¬t ≤ g*2^(e-1) := Nat.find_min he (show e-1 < e by omega)
  rw [show (2:ℕ)^e = 2^(e-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)],← mul_assoc]
  omega

private theorem cubic (hd : 40 ≤ d) : 2048*d^3 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have h := Nat.pow_le_pow_left (show 10*(j+1) ≤ 11*j by omega) 3
    rw [mul_pow,mul_pow] at h
    rw [pow_succ 2 j]
    omega

def labels (k : ℕ) := Nat.log 2 (k+2)+2

theorem labels_bounds (k : ℕ) : 2*(k+2) ≤ 2^labels k ∧ labels k ≤ k+4 := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+2)
  unfold labels
  rw [pow_succ 2 (Nat.log 2 (k+2)+1)]
  have := Nat.log_le_self 2 (k+2)
  omega

theorem labels_small (hk : 2 ≤ k) : labels k ≤ 5*2^loss k := by
  have he : k+2 < 2^(Nat.log 2 k+2) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
    rw [pow_succ 2 (Nat.log 2 k+1)]
    omega
  have h₁ := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : k+2 ≠ 0)).mpr he
  have h₂ : Nat.log 2 k < 2^(loss k+1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  have := Nat.two_pow_pos (loss k)
  unfold labels
  omega

theorem range_parameters (hd : d = Nat.clog 2 n) (hl : 40 ≤ d)
    (hk : 2 ≤ k) (hc : 256*k^2*d ≤ n) (hr : r ≤ k) :
    ∃ e t : ℕ, 80 ≤ n ∧ k+e ≤ n ∧ 0 < t ∧ t ≤ n ∧ 4*((k+e+r)*t) ≤ n ∧
      (k+e)*d ≤ t ∧ t ≤ labels k*2^e ∧ labels k*2^e ≤ 2*t := by
  have hn : 1 < n := by
    have h := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hk 2))
    omega
  have hd' : 2^(d-1) < n := by rw [hd]; exact Nat.pow_pred_clog_lt_self (by decide) hn
  have hp := cubic hl
  rw [show (2:ℕ)^d = 2^(d-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at hp
  have h₁ : 8*(k+2*d)^2*d ≤ n := by
    nlinarith only [hc,hp,hd',Nat.zero_le n,Nat.mul_le_mul_right d
      (show (k+2*d)^2 ≤ 2*k^2+8*d^2 by nlinarith [sq_nonneg ((k:ℤ)-2*d)])]
  let t := (k+2*d)*d
  have h₂ : 8*(k+2*d)*t ≤ n := by unfold t; convert h₁ using 1; ring
  have h₃ : k+2*d ≤ t := Nat.le_mul_of_pos_right _ (by omega)
  have ht : t ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < 8*(k+2*d))).trans h₂
  have ht' : t ≤ 2^(2*d) := ht.trans ((Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨e,he,ha,hb⟩ := dyadic_suffix (by unfold labels; omega : 0 < labels k)
    ((labels_bounds k).2.trans (by omega)) ht'
  refine ⟨e,t,by omega,by omega,by omega,ht,?_,
    Nat.mul_le_mul_right d (by omega),ha,hb⟩
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right t (by omega : 4*(k+e+r) ≤ 8*(k+2*d))).trans h₂

end Exposure
