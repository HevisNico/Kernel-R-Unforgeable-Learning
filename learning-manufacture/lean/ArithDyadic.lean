module

public import ArithPrices

/-! Dyadic two-tree bound for cube cancellation and a projected inverse
in any binary basis, including a fixed degree-four polynomial twist. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {I : Type} [Fintype I] [DecidableEq I] {k m b : ℕ} {δ : ℝ}

theorem dyadic_tests {f : (I → F) → ℝ} (hf : Cancels Four f δ) (hd : 0 ≤ δ)
    (hb : 0 < b) (hs : 2^shiftBits k*b ≤ Fintype.card I)
    (hm : m = Fintype.card I/2^(k+1)) (hδ : δ ≤ 1/(2:ℝ)^saving k b) :
    Tests m f (1/2^b) := by
  obtain ⟨hl,hu,hr,hc,_⟩ := lengths hb hs hm
  have ht := price_lower (by omega : b ≤ m) hu hr
  refine two_tests hf hd (by omega : b ≤ m) hu (by positivity) ?_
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

variable {V E : Type} [AddCommGroup V] [Fintype V] [Module F V]
  [Field E] [Fintype E] [Algebra F E]

theorem Cancels.coordinates {f : V → ℝ} (hf : Cancels Four f δ) (B : (I → F) ≃ₗ[F] V) :
    Cancels Four (fun x => f (B x)) δ := by
  refine ⟨fun _ => hf.1 _,?_⟩
  intro h hh
  have he : Free (fun i => B (h i)) := by
    intro t ht
    rw [← map_sum]
    exact (map_ne_zero_iff B B.injective).mpr (hh t ht)
  refine le_trans (le_of_eq ?_) (hf.2 _ he)
  congr 1
  exact Fintype.expect_equiv B.toEquiv _ _ (fun x => by simp [map_sum])

theorem inverse_tests (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) {p : (I → F) → F} (hp : DegreeAtMost Four p)
    (hb : 0 < b) (hs : 2^shiftBits k*b ≤ Fintype.card I)
    (hm : m = Fintype.card I/2^(k+1)) :
    Tests m (fun x => sign (χ (B x)⁻¹)*sign (p x)) (1/2^b) := by
  have he : Fintype.card E = 2^Fintype.card I := by
    rw [← Fintype.card_congr B.toEquiv,Fintype.card_fun,ZMod.card]
  have hc := (((inverse_cancels Four hw hχ).coordinates B).twist hp)
  rw [he,show Fintype.card Four = 4 by decide] at hc
  apply dyadic_tests hc (beta_pos (by positivity) (by positivity)) hb hs hm
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact beta_bound (b := 6) (by decide) (lengths hb hs hm).2.2.2.2

end Arithmetic
