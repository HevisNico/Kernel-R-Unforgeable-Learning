module

public import ArithShiftTwisted
public import ArithLayerReduction

/-! A uniform inner panel bound also pays for the cube average
of overlapping nondeterministic records. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
namespace CharacterSum
variable {I : Type} [Fintype I] [DecidableEq I] {m b k : ℕ} {f : (I → F) → ℝ}

theorem panel_price [Nonempty (Panel I b)] {δ : ℝ}
    (hf : PanelAverage b f (δ+15/((Fintype.card I).choose b:ℝ)))
    (hb : 0 < b) (hs : 2^shiftBits k*b ≤ Fintype.card I)
    (hm : m = Fintype.card I/2^(k+1)) (hδ : δ ≤ 1/(2:ℝ)^saving k b) :
    CubePrice m b f := by
  obtain ⟨hl,hu,hr,hc,_⟩ := lengths hb hs hm
  have ht := price_lower (by omega : b ≤ m) hu hr
  refine le_trans (expect_le univ_nonempty fun z _ =>
    (expect_le_expect fun _ _ => le_abs_self _).trans (hf z)) ?_
  have hM := panel_count hc
  refine (add_le_add hδ (div_le_div_of_nonneg_left (by positivity) (by positivity) hM)).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 4) (by positivity)) 16)
  rw [← add_div,div_pow,one_pow,div_mul_div_comm,one_mul,div_pow,one_pow,← pow_mul,
    ← pow_add,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (1:ℝ)+15 = 2^4 by norm_num,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold saving
  ring_nf
  omega

end CharacterSum

end Arithmetic
