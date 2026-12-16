module

public import ArithEpochPrice

/-! For projected inversion, pay the dependent directions by counting
panels and the independent directions by the simple-pole character bound. -/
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

theorem axes_card (e : ℕ) : Fintype.card (Axes e) = 4*e := by
  simp only [Axes,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem inverse_cubes (hw : SimplePoleBound E) {χ : Mask E} (hχ : χ ≠ 0)
    (hc : Fintype.card E = 2^Fintype.card I) (he : 0 < e) (hb : 0 < b)
    (hs : 2^shift (4*e) k*b ≤ Fintype.card I) (hm : m = Fintype.card I/2^(k+1)) :
    SmallCubes I e m b (fun x => sign (χ x⁻¹)) := by
  obtain ⟨hl,hu,hr,hp,ha⟩ := lengths (by positivity) hb hs hm
  have hn := panels hp
  have : Nonempty (Panel I b) := Fintype.card_pos_iff.mp
    (by exact_mod_cast (show (0:ℝ) < Fintype.card (Panel I b) from lt_of_lt_of_le (by positivity) hn))
  intro u h
  have hh := inverse_cancels (Axes e) hw hχ
  rw [axes_card,hc] at hh
  have hd := hh.average (beta_pos (by positivity) (by positivity)) u h
  rw [axes_card] at hd
  refine hd.trans (pay hb hl hu hr ?_ (fraction hp ?_))
  · have hm' : 3*2^(4*e) ≤ 2^(4*e+2) := by rw [pow_add,mul_comm 3]; omega
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (beta_bound hm' ha).trans (one_le_pow₀ (by norm_num))
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Epochs

end Arithmetic
