module

public import ArithShiftCell

/-! Pay for all sparse cells to obtain a uniform estimate on
independent fourth differences of the residue decision. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {n p t b : ℕ} [Fact p.Prime] {L : ℝ}

def cost (p n b t : ℕ) (L : ℝ) := (2:ℝ)^(8*b)*(L*(64*p/t)+16)/2^n

theorem residue_cube (ht : 1024 ≤ t^2) (ht' : (t^2)^2 ≤ p) (hp : 2^n < p)
    (hl : 0 ≤ L) (hb : DigitBudget p n b L) {s : Finset (Fin n)} (hs : s.card ≤ 8*b)
    {h : Four → Fin n → F} (hf : Free h) (hd : Covers s h) (a : ZMod p) :
    |cube (residueBit a) h| ≤ cost p n b t L := by
  rw [cube,powerset_univ,expect_eq_sum_div_card,card_univ,abs_div,Nat.abs_cast,
    Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,
    ← sum_fiberwise _ (readDigits s)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    fun u _ => cell_bound ht ht' hp hf hd u (hb s hs u) a).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,ZMod.card,
    Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)

end CharacterSum

end Arithmetic
