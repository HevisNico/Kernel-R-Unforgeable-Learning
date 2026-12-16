module

public import AndreevTowerFibers
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # A uniform upper bound at the fixed modulus

Use the continuous remainder of the four Dirichlet series after removal
of their poles. The first moment can be restricted to any finite window
and the modulus of the progressions above 12 can grow arbitrarily.
-/

@[expose] public section
noncomputable section
namespace Andreev.Tower
open Finset Moments ArithmeticFunction.vonMangoldt

def seriesTerm (h : Small) (s : ℝ) (n : ℕ) :=
  residueClass h.val n / (n : ℝ) ^ (1+s)

theorem series_nonneg (h : Small) (s : ℝ) (n : ℕ) : 0 ≤ seriesTerm h s n :=
  div_nonneg (residueClass_nonneg h.val n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem series_summable (h : Small) {s : ℝ} (hs : 0 < s) : Summable (seriesTerm h s) := by
  have large : 1 < 1+s := by linarith
  exact LSeries.summable_real_of_abscissaOfAbsConv_lt (f := residueClass h.val) (x := 1+s)
    ((abscissaOfAbsConv_residueClass_le_one h.val).trans_lt (by exact_mod_cast large))

open Complex in
theorem expansion (h : Small) {s : ℝ} (hs : 0 < s) :
    ∑' n, seriesTerm h s n =
      (LFunctionResidueClassAux h.val ((1+s : ℝ) : ℂ)).re + (1/4) / s := by
  have large : 1 < 1+s := by linarith
  have bridge : ((∑' n, seriesTerm h s n : ℝ) : ℂ) =
      LSeries (fun n => (residueClass h.val n : ℂ)) ((1+s : ℝ) : ℂ) := by
    rw [ofReal_tsum, LSeries]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      rw [seriesTerm, residueClass_apply_zero, zero_div, ofReal_zero, LSeries.term_zero]
    · rw [seriesTerm, LSeries.term_of_ne_zero hn, ofReal_div,
        ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
  apply ofReal_injective
  rw [bridge, ofReal_add, ← LFunctionResidueClassAux_real h.isUnit large,
    eqOn_LFunctionResidueClassAux h.isUnit (show 1 < ((1+s : ℝ) : ℂ).re from large),
    show Nat.totient 12 = 4 by decide]
  push_cast
  rw [add_sub_cancel_left, one_div, sub_add_cancel]

theorem remainder_bound (h : Small) : ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∑' n, seriesTerm h s n ≤ C + (1/4) / s := by
  have cont : ContinuousOn (fun x : ℝ => (LFunctionResidueClassAux h.val x).re) (Set.Icc 1 2) := by
    apply Complex.continuous_re.comp_continuousOn (f := fun x : ℝ => LFunctionResidueClassAux h.val x)
    exact (continuousOn_LFunctionResidueClassAux h.val).comp Complex.continuous_ofReal.continuousOn
      fun _ hx => hx.1
  obtain ⟨C,hC⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image cont)
  refine ⟨C, fun s hs small => ?_⟩
  rw [expansion h hs]
  apply add_le_add_left
  apply hC
  exact ⟨1+s, ⟨by linarith, by linarith⟩, rfl⟩

theorem small_parameter : ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, 0 < s → s ≤ η → ∀ h : Small,
    s * (∑' n, seriesTerm h s n) ≤ (1+tolerance)/4 := by
  choose D bd using remainder_bound
  let C := (∑ h, |D h|) + 1
  have pos : 0 < C := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  refine ⟨min 1 (tolerance / 4 / C), lt_min zero_lt_one
    (div_pos (by unfold tolerance; norm_num) pos), ?_⟩
  intro s hs tiny h
  obtain ⟨small,limit⟩ := le_min_iff.mp tiny
  have cap : D h ≤ C :=
    (le_abs_self _).trans ((single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _)
      (mem_univ h)).trans (le_add_of_nonneg_right zero_le_one))
  have aux := (bd h s hs small).trans (add_le_add_left cap _)
  have key := mul_le_mul_of_nonneg_left aux hs.le
  rw [mul_add, mul_div_cancel₀ _ hs.ne'] at key
  linarith only [key, (le_div_iff₀ pos).mp limit]

theorem fixed_series (k X : ℕ) (w : ℕ → ℝ) {s : ℝ} (hs : 0 < s)
    (dom : ∀ p : ℕ, p.Prime → w p ≤
      (Fintype.card (GroupAt k) : ℝ) * s * (Real.log p / (p : ℝ) ^ (1+s)))
    (small : ∀ h : Small, s * (∑' n, seriesTerm h s n) ≤ (1+tolerance)/4) (h : Small) :
    ∑ x ∈ fiber (project k) h, weights k X w x ≤
      ((1+tolerance)/4) * (Fintype.card (GroupAt k) : ℝ) := by
  let N := (Fintype.card (GroupAt k) : ℝ)
  have pos : 0 ≤ N := Nat.cast_nonneg _
  have aux (p : ℕ) (hp : p.Prime) (e : (p : ZMod 12) = h.val) :
      w p ≤ N * s * seriesTerm h s p := by
    rw [seriesTerm, residueClass, Set.indicator_of_mem
      (show p ∈ {n : ℕ | (n : ZMod 12) = h.val} from e),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact dom p hp
  apply (fiber_bound k X h w _ (fun n => mul_nonneg (mul_nonneg pos hs.le)
    (series_nonneg h s n)) aux).trans
  rw [← mul_sum, mul_assoc, mul_comm _ (Fintype.card (GroupAt k) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ pos
  exact (mul_le_mul_of_nonneg_left ((series_summable h hs).sum_le_tsum _
    (fun n _ => series_nonneg h s n)) hs.le).trans (small h)

end Andreev.Tower
end
