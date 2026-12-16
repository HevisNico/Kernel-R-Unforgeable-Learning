module

public import ArithWeilPoleDegree

/-! The elementary Hasse derivative estimate is uniform over
binary fields. Removing the poles changes the sum by at most their
number, which is absorbed in the rough constant. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Exposure
variable {K J : Type} [Field K] {s : Finset J} {v : J → K} {i j : J} [Algebra F K] {c : J → K} {χ : Mask K}
variable [Fintype K]

theorem rough_sum (hs : s.Nonempty) (hv : Set.InjOn v s)
    (hc : ∀ j ∈ s, c j ≠ 0) (hχ : χ ≠ 0) :
    |∑ x : K, sign (χ (∑ j ∈ s, c j*(x+v j)⁻¹))| ≤
      192*s.card*Real.sqrt (Fintype.card K) := by
  have hn (j) (hj : j ∈ s) : scale χ (c j) ≠ 0 := by
    intro he
    apply hχ
    apply LinearMap.ext
    intro x
    have hu := DFunLike.congr_fun he (x/c j)
    simpa [scale,mul_div_cancel₀ _ (hc j hj)] using hu
  have hh := BinarySum.parity s v _ hs hv hn
  simp only [scale,LinearMap.coe_mk,AddHom.coe_mk,← map_sum] at hh
  rw [expect_eq_sum_div_card,card_univ,abs_div,Nat.abs_cast,beta] at hh
  replace hh := (div_le_div_iff_of_pos_right (by positivity)).mp hh
  have hp : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have he : 1 ≤ Real.sqrt (Fintype.card K) := Real.one_le_sqrt.mpr hp
  push_cast at hh
  nlinarith only [hh,he,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) s.card)]

theorem rough_off (hs : s.Nonempty) (hv : Set.InjOn v s)
    (hc : ∀ j ∈ s, c j ≠ 0) (hχ : χ ≠ 0) :
    |∑ x : K with ∀ j ∈ s, x+v j ≠ 0, sign (χ (∑ j ∈ s, c j*(x+v j)⁻¹))| ≤
      193*s.card*Real.sqrt (Fintype.card K) := by
  let A := fun x => ∀ j ∈ s, x+v j ≠ 0
  let f := fun x => sign (χ (∑ j ∈ s, c j*(x+v j)⁻¹))
  have hl : univ.filter (fun x => ¬ A x) ⊆ s.image (fun i => -v i) := by
    intro x hx
    have he := (mem_filter.mp hx).2
    unfold A at he
    push Not at he
    obtain ⟨j,hj,hz⟩ := he
    exact mem_image.mpr ⟨j,hj,(eq_neg_of_add_eq_zero_left hz).symm⟩
  have hh : |∑ x : K with ¬ A x, f x| ≤ (s.card:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [f,abs_sign,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card hl).trans card_image_le
  have he : 1 ≤ Real.sqrt (Fintype.card K) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := K))
  rw [eq_sub_of_add_eq (sum_filter_add_sum_filter_not univ A f)]
  refine (abs_sub _ _).trans ((add_le_add (rough_sum hs hv hc hχ) hh).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) s.card)]

end Arithmetic.Weil
