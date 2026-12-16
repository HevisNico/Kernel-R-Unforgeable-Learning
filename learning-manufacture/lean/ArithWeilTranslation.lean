module

public import ArithWeilDescent

/-! A rank-one perturbation preserves every monic degree above
its own. If the weight changes sign, the corresponding coefficient
vanishes by a permutation of this finite set. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K : Type} [Field K] [Fintype K] {N n : ℕ} {P Q f g : K[X]}

def move (a : K) (H P : K[X]) := P + C (P.eval a)*H

omit [Fintype K] in
theorem move_eval (a : K) (H P : K[X]) :
    (move a H P).eval a = P.eval a * (1+H.eval a) := by
  simp [move,mul_add]

omit [Fintype K] in
theorem move_injective {a : K} {H : K[X]} (hh : 1+H.eval a ≠ 0) :
    Function.Injective (move a H) := by
  intro p q he
  have ha := congrArg (eval a) he
  rw [move_eval,move_eval] at ha
  have hb := mul_right_cancel₀ hh ha
  unfold move at he
  rw [hb] at he
  exact add_right_cancel he

omit [Fintype K] in
theorem move_monic {H : K[X]} (a : K) (hm : P.Monic) (hd : H.natDegree < P.natDegree) :
    (move a H P).Monic ∧ (move a H P).natDegree = P.natDegree := by
  have hl := (natDegree_C_mul_le (P.eval a) H).trans_lt hd
  exact ⟨hm.add_of_left (degree_lt_degree hl),natDegree_add_eq_left_of_natDegree_lt hl⟩

theorem vanish {a : K} {H : K[X]} {w : K[X] → ℂ}
    (hh : 1+H.eval a ≠ 0) (hn : H.natDegree < N)
    (hw : ∀ P ∈ monics K N, w (move a H P) = -w P) :
    totals w N = 0 := by
  have hi := move_injective hh
  have he : (monics K N).image (move a H) = monics K N := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ hi).ge
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hm,hd⟩ := mem_monics.mp hq
    have hu := move_monic a hm (hn.trans_eq hd.symm)
    exact mem_monics.mpr ⟨hu.1,hu.2.trans hd⟩
  have ho : totals w N = -totals w N := by
    calc
      _ = ∑ P ∈ (monics K N).image (move a H), w P := by rw [he]; rfl
      _ = _ := by rw [sum_image hi.injOn,sum_congr rfl hw,sum_neg_distrib]; rfl
  have hz : (2:ℂ)*totals w N = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp ho
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end Arithmetic.Weil
