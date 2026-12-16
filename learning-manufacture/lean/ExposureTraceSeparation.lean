module

public import ExposureTraceDecay
public import ExposureSeparation

/-! The same inverse map separates observation orders. Six
additional exponent bits cover the unconditional character estimate. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {E V : Type} [Field E] [Fintype E] [Algebra F E] [AddCommGroup V]
  [Module F V] [Fintype V] {n k r d j g h a w : ℕ}

theorem separated (B : (Fin n → F) ≃ₗ[F] E)
    {P : E →ₗ[F] V} (hp : Function.Surjective P) (hq : Fintype.card V = 2^r)
    (hk : k ≤ n) (hr : r ≤ k) (hd : n ≤ k*2^d) (hj : 0 < j) (hg : 2*j ≤ 2^g)
    (h₁ : w+(d+2)*k+(5*g+2)*j ≤ r*j)
    (h₂ : 2*(w+(d+2)*k+k*(2*j)+(g+9)) ≤ n)
    (hh : h ≤ n-k) (hl : (h-1)*2^a < k+h) (ho : 0 < h) :
    Transcript (n-k) (inverse B P) (Real.sqrt ((2:ℝ)^r/(2*2^k)) + 2/2^w) ∧
    ∃ b : V → Test (Fin n), (∀ y, Reads (Fin n) (n-k) (b y)) ∧
      (∀ x, b (inverse B P x) x = true) ∧ 1 - budget k h a (2^r) ≤ gap (inverse B P) b := by
  have hi : Fintype.card (Fin n) = k+(n-k) := by rw [Fintype.card_fin]; omega
  refine ⟨?_,by rw [← hq]; exact columns _ hi hh hl ho⟩
  have hu (s : Finset (Fin n)) (_ : s.card = k) :
      Sparse (table (inverse B P) s) (4*j) (beta (2^n) (64*(4*j))) := by
    intro L hL hs
    have eq := table_parity B hp s L hL
    rw [field_size B] at eq
    exact eq.trans (beta_mono (Nat.mul_le_mul_left _ hs))
  have hn := beta_pos (show 0 < 2^n by positivity) (show 0 < 64*(4*j) by omega)
  have hb := collision_transcript hi hu hn hj (hq.trans_le (Nat.pow_le_pow_right (by decide) hr))
  rw [hq,Nat.cast_pow,Nat.cast_ofNat,Nat.add_sub_of_le hk] at hb
  intro b hread
  refine (hb b hread).trans (add_le_add_right ?_ _)
  rw [mul_add,show (2:ℝ)/2^w = 1/2^w+1/2^w by ring]
  have hc := direction_count hk hd
  apply add_le_add
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      mul_comm _ ((2:ℝ)^w),← mul_assoc,← pow_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) (graph_cost hj hg)
      (by unfold graphCost; positivity) (by positivity)).trans ?_
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) h₁
  rw [le_div_iff₀ (by positivity),mul_comm _ ((2:ℝ)^w),← mul_assoc,← mul_assoc,← pow_mul]
  have he : 3*(64*(4*j)) ≤ 2^(g+9) := by rw [pow_add]; omega
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)) hn).trans ?_
  rw [← pow_add,← pow_add]
  exact beta_bound he h₂

end Exposure.TraceBounds
