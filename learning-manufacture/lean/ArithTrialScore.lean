module

public import ArithTrialFix
public import ArithScore

/-! Rewrite a full block of ordinary binary inputs as a uniform
low-word average, without changing the interleaved transcript. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {n j p T a : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Ω]
  (D : Ω → Interleaved (Fin n) Q) (out : Ω → Q × Tape Q T a → ℝ)

def score (p : ℕ) [Fact p.Prime] (μ : Ω → ℝ) (i : ℕ) :=
  ∑ c, μ c * (residue (i : ZMod p) * out c ((D c).run a T (notationBits n i)))

theorem score_bound (unit : ∀ c q, |out c q| ≤ 1) (μ : Ω → ℝ)
    (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) (i : ℕ) :
    |score D out p μ i| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hμ.le)
  apply sum_le_sum
  intro c _
  rw [abs_mul,abs_of_nonneg (hu c),abs_mul,residue_abs,one_mul]
  exact mul_le_of_le_one_right (hu c) (unit _ _)

theorem score_block (μ : Ω → ℝ) (hj : 0 < j) (d : ℕ) :
    (∑ i ∈ range (2^j), score D out p μ (2^j*d+i))/(2:ℝ)^j =
      ∑ c, μ c * 𝔼 x : Fin j → F, residueBit (↑(2^j*d : ℕ) : ZMod p) x *
        out c (((D c).restrictWord hj d a).run a T x) := by
  have he (g : ℕ → ℝ) : (∑ i ∈ range (2^j), g i)/(2:ℝ)^j =
      𝔼 x : Fin j → F, g (indexWord j x).val := by
    rw [expect_eq_sum_div_card,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,← Fin.sum_univ_eq_sum_range]
    exact congrArg (fun z : ℝ => z/2^j)
      ((indexWord j).sum_comp (fun i => g i.val)).symm
  rw [he (fun i => score D out p μ (2^j*d+i))]
  simp only [score,restrict_run _ hj,← Exposure.sum_avg,← mul_expect,residueBit,Nat.cast_add]
  rfl

end Interleaved

end Arithmetic
