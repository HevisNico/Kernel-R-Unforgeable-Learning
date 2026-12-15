module

public import ArithSparseDigits

/-! A version of the time-block test restricted to the ordinary digit basis.
Only pairs of panel masks occur in the average. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
variable {I : Type} [Fintype I] [DecidableEq I] {m b k : ℕ} {η : ℝ} {f : (I → F) → ℝ}

def PanelAverage (b : ℕ) (f : (I → F) → ℝ) (η : ℝ) :=
  ∀ z : Four → Panel I b, (𝔼 w, |cube f (dirs (fun _ => incidence) z w)|) ≤ η

theorem panel_tests (hf : PanelAverage b f η) (hb : b ≤ m) (hm : m ≤ Fintype.card I)
    (hc : η ≤ (ratio (Fintype.card I) m b ^ 4 * (1/2^b))^16) :
    Tests m f (1/2^b) := by
  intro R T hR hr hT ht
  have hn : Fintype.card (Panel I b) = (Fintype.card I).choose b := by
    simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ]
  have : Nonempty (Panel I b) := Fintype.card_pos_iff.mp (hn.symm ▸ Nat.choose_pos (hb.trans hm))
  have hp : 0 < ratio (Fintype.card I) m b :=
    div_pos (by exact_mod_cast Nat.choose_pos hb)
      (by exact_mod_cast Nat.choose_pos (hb.trans hm))
  let D := fun c : Bool =>
    if c then tree_pair (LinearEquiv.refl F _) b R hr Complex.re rfl
        (fun x => (Complex.abs_re_le_norm _).trans (hR x))
    else tree_pair (LinearEquiv.refl F _) b T ht Complex.re rfl
        (fun x => (Complex.abs_re_le_norm _).trans (hT x))
  have hh := (simultaneous D f).trans (show (𝔼 z, 𝔼 w, cube f (dirs (slots D) z w)) ≤ η by
    have hu : slots D = fun _ => incidence := by
      funext i
      unfold slots D
      split <;> rfl
    rw [hu]
    exact expect_le univ_nonempty fun z _ =>
      (expect_le_expect fun _ _ => le_abs_self _).trans (hf z))
  rw [Fintype.card_bool,← pow_mul] at hh
  norm_num [D,tree_pair] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hp 4)
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,show (16:ℕ) = 2*8 from rfl,(even_two_mul _).pow_abs,← mul_pow]
  exact hh.trans hc

theorem panel_dyadic {δ : ℝ} (hf : PanelAverage b f (δ+15/((Fintype.card I).choose b:ℝ)))
    (hb : 0 < b) (hs : 2^shiftBits k*b ≤ Fintype.card I)
    (hm : m = Fintype.card I/2^(k+1)) (hδ : δ ≤ 1/(2:ℝ)^saving k b) :
    Tests m f (1/2^b) := by
  obtain ⟨hl,hu,hr,hc,_⟩ := lengths hb hs hm
  have ht := price_lower (by omega : b ≤ m) hu hr
  refine panel_tests hf (by omega : b ≤ m) hu ?_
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

end Arithmetic
