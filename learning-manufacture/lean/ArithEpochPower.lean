module

public import ArithEpochInverse

/-! The determinant estimate for the power 2^(4e+1)−1
requires no analytic hypothesis. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
namespace Epochs
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Fintype E] [Algebra F E]
  {e b k m : ℕ}

theorem power_cubes {χ : Mask E} (hχ : χ ≠ 0) (he : 0 < e) (hb : 0 < b)
    (hs : 2^shift (4*e) k*b ≤ Fintype.card I) (hm : m = Fintype.card I/2^(k+1)) :
    SmallCubes I e m b (power χ (4*e)) := by
  obtain ⟨hl,hu,hr,hp,_⟩ := lengths (by positivity) hb hs hm
  have hn := panels hp
  have : Nonempty (Panel I b) := Fintype.card_pos_iff.mp
    (by exact_mod_cast (show (0:ℝ) < Fintype.card (Panel I b) from lt_of_lt_of_le (by positivity) hn))
  intro u h
  apply expect_le univ_nonempty
  intro z _
  have hh := power_average hχ u h ((⟨0,he⟩,true),true) z
  rw [axes_card] at hh
  refine (expect_le_expect (fun _ _ => le_abs_self _)).trans (hh.trans (pay hb hl hu hr
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hn) (fraction hp ?_)))
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Epochs

end Arithmetic
