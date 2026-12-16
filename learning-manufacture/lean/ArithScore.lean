module

public import ArithInterval

/-! Link the sign to actual quadratic residuosity. Averaging the program
inside a binary block gives the exact low-word correlation for that prefix. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {n j p S T k b : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω] {L : ℝ}

theorem residue_is_square (x : ZMod p) :
    residue x = if IsSquare x then 1 else -1 := by
  by_cases hx : x = 0
  · simp [residue,hx]
  by_cases h : IsSquare x
  · simp [residue,character,hx,h,(quadraticChar_one_iff_isSquare hx).mpr h]
  simp [residue,character,hx,h,quadraticChar_neg_one_iff_not_isSquare.mpr h]

def residueScore (p T : ℕ) [Fact p.Prime] (P : Ω → Program (Fin n) F Q)
    (out : Ω → Q → ℝ) (μ : Ω → ℝ) (i : ℕ) :=
  ∑ c, μ c * (residue (i : ZMod p) * out c ((P c).state (notationBits n i) T))

omit [Fintype Q] in
theorem score_bound (P : Ω → Program (Fin n) F Q)
    (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) (i : ℕ) :
    |residueScore p T P out μ i| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hμ.le)
  apply sum_le_sum
  intro c _
  rw [abs_mul,abs_of_nonneg (hu c),abs_mul,residue_abs,one_mul]
  exact mul_le_of_le_one_right (hu c) (unit _ _)

omit [Fintype Q] in
theorem score_block (P : Ω → Program (Fin n) F Q)
    (out : Ω → Q → ℝ) (μ : Ω → ℝ) (hj : 0 < j) (d : ℕ) :
    (∑ i ∈ range (2^j), residueScore p T P out μ (2^j*d+i))/(2:ℝ)^j =
      ∑ c, μ c * 𝔼 x : Fin j → F, residueBit (↑(2^j*d : ℕ) : ZMod p) x *
        out c ((fixPrefix (P c) hj d).state x T) := by
  have he (g : ℕ → ℝ) : (∑ i ∈ range (2^j), g i)/(2:ℝ)^j =
      𝔼 x : Fin j → F, g (indexWord j x).val := by
    rw [expect_eq_sum_div_card,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_ofNat,← Fin.sum_univ_eq_sum_range]
    exact congrArg (fun z : ℝ => z/2^j)
      ((indexWord j).sum_comp (fun i => g i.val)).symm
  rw [he (fun i => residueScore p T P out μ (2^j*d+i))]
  simp only [residueScore,prefix_state _ hj,← Exposure.sum_avg,← mul_expect,residueBit,
    Nat.cast_add]
  rfl

end Arithmetic
