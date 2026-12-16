module

public import ArithTraceMask

/-! Bound the size of either trace class away from the denominator
zeros. Centering at half the field size gives square-root cancellation. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] [Fintype K] [Algebra F K] {m : ℕ}

theorem count_bound {f G : K[X]} (hm : 0 < m)
    (hf : f.natDegree ≤ m) (hg : (X*G).natDegree = m)
    (hf' : f.eval 0 ≠ 0) (hg' : G.eval 0 ≠ 0) (v : F) (s : Finset K)
    (hc : ∀ x ∈ s, (X*G).eval x ≠ 0 ∧ Algebra.trace F K (f.eval x / (X*G).eval x) = v) :
    2*(s.card:ℝ) ≤ Fintype.card K + 66*m*Real.sqrt (Fintype.card K) := by
  have : CharP K 2 := charP_of_injective_algebraMap' F 2
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Module.finrank_pos (R := F) (M := K)).ne'
  have hq : Fintype.card K = 2^(n+1) := by
    rw [Module.card_eq_pow_finrank (K := F),hn,ZMod.card]
  let t := 2^((n+1)/2)
  obtain ⟨hlo,hhi⟩ := dyadic n
  have hp : (Fintype.card K:ℝ) ≤ 2*(t:ℝ)^2 := by rw [hq]; exact_mod_cast hhi
  have hsq : (Fintype.card K:ℝ) ≤ 2*t*Real.sqrt (Fintype.card K) := by
    have hu : Real.sqrt (Fintype.card K) ≤ 2*t := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith⟩
    exact (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm.le.trans
      (mul_le_mul_of_nonneg_right hu (by positivity))
  have hs : (0:ℝ) < t := by unfold t; positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  by_cases ht : 8 ≤ t
  · obtain ⟨hD,hd⟩ := room hm ht hlo
    have hu := count hf hg hf' hg' hq hD hd s (algebraMap F K v)
      (fun x hx => ⟨(hc x hx).1,by rw [eval_trace hn _ _ x (hc x hx).1,(hc x hx).2]⟩)
    have hl : (s.card:ℝ)*(2*t) ≤ Fintype.card K*((t:ℝ)+32*m+m) := by
      rw [hq]
      exact_mod_cast hu
    apply le_of_mul_le_mul_right _ hs
    linarith only [hl,mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) m)]
  have he : (s.card:ℝ) ≤ Fintype.card K := by exact_mod_cast card_le_univ s
  have ht' : (t:ℝ) ≤ 8 := by exact_mod_cast (by omega : t ≤ 8)
  have := mul_le_mul_of_nonneg_right (show 2*(t:ℝ) ≤ 66*m by linarith)
    (Real.sqrt_nonneg (Fintype.card K:ℝ))
  linarith

end BinarySum

end Arithmetic
