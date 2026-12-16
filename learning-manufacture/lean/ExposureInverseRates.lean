module

public import ExposureSeparation

/-! The small-table and large-moment parameter regimes for a prescribed
projection. The integer budgets avoid real logarithms and their rounding. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic

variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n k r d e t g b a : ℕ}

theorem small_inverse (hw : SimplePoleBound E) (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hk : k+e ≤ n) (hr : r ≤ k) (hl : 2 ≤ k) (hn : n ≤ 2^(2*(k+e)+2))
    (hm : 2*(a+r*2^(k+e)+(k+e+2)) ≤ n) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 2) :
    (3*2^r + 4*(k+2:ℝ)^3 ≤ 2^k*ε^2 →
      Transcript (n-k) (inverse B P) (ε+1/2^(k+e)+n.choose (k+e)/2^a)) ∧
    (2^r * (3+4*(k+2:ℝ)^3) ≤ 2^k*ε^2 →
      Secure (n-k) (inverse B P) (ε+1/2^(k+e)+2^r*n.choose (k+e)/2^a)) := by
  have hh := inverse_law hw B hp (k+e)
  rw [field_size B,hq] at hh
  have hu : TableLaw (inverse B P) (k+e) (1/2^a) := by
    intro s hs p
    refine (hh s hs p).trans (add_le_add_right ((le_div_iff₀ (by positivity)).mpr ?_) _)
    rw [mul_comm]; exact table_error hm
  have hi : Fintype.card (Fin n) = k+e+(n-(k+e)) := by rw [Fintype.card_fin]; omega
  rw [show n-k = n-(k+e)+e by omega]
  have hn' : Fintype.card (Fin n) ≤ 2^(2*(k+e)+2) := by rwa [Fintype.card_fin]
  constructor
  · intro hs
    simpa only [Fintype.card_fin,mul_one_div] using small_transcript hu hi hl hn' he he'
      (by rwa [hq,Nat.cast_pow,Nat.cast_ofNat])
  intro hs
  simpa only [Fintype.card_fin,hq,Nat.cast_pow,Nat.cast_ofNat,mul_one_div] using
    small_candidate hu hi hl hn' (hq.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      he he' (by rwa [hq,Nat.cast_pow,Nat.cast_ofNat])

theorem large_inverse (hw : SimplePoleBound E) (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hn : 80 ≤ n) (hk : k ≤ n) (hr : r ≤ k) (ht : 0 < t) (ht' : t ≤ n)
    (hc : 8*(k*t) ≤ n) (hd : n ≤ k*2^d) (hg : 2*(k+2) ≤ 2^g)
    (hu : (d+2)*k+g ≤ b*t) (hv : 12*t ≤ 2^e) (hs : b+e+r+2*a ≤ k) :
    Secure (n-k) (inverse B P) (1/2^a) := by
  have hm : t*2^r ≤ 2^k := by
    refine (Nat.mul_le_mul_right _ (show t ≤ 2^e by omega)).trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : (alternatives n k 0:ℝ) ≤ ((2:ℝ)^b)^t := by
    simp only [alternatives,add_zero,pow_zero,pow_one,Nat.cast_mul,← pow_mul]
    have hh : (2:ℝ)*(k+2:ℕ) ≤ 2^g := by exact_mod_cast hg
    push_cast at hh ⊢
    refine (mul_le_mul (direction_count hk hd) hh (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hu
  refine projected_bound hw B hp hq hn hk ht ht' hm ?_ (by positivity) he (by positivity) ?_
  · rw [add_mul]; nlinarith [Nat.mul_le_mul_right t hr]
  have hl : 12*(t:ℝ) ≤ 2^e := by exact_mod_cast hv
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),mul_right_comm 12,
    ← pow_mul,mul_comm a]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity)) (by positivity)).trans ?_
  rw [mul_comm ((2:ℝ)^e),← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hs

end Exposure
