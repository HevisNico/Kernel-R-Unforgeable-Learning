module

public import ExposureParseval

/-! The analytic input is isolated as an off-pole character-sum inequality.
All steps that change the domain, combine masks or restore poles are separate. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open scoped ProbeBounds.Sampling
variable {E J : Type} [Field E] [Fintype E] [Algebra F E]

/-- Additive rational character estimate used in both papers. Only the sum
outside the simple poles is part of this hypothesis. -/
def SimplePoleBound (E : Type) [Field E] [Fintype E] [Algebra F E] : Prop :=
  ∀ (J : Type) (s : Finset J) (v c : J → E) (χ : Mask E),
    s.Nonempty → Set.InjOn v s → (∀ j ∈ s, c j ≠ 0) → χ ≠ 0 →
    |∑ x : E with ∀ j ∈ s, x + v j ≠ 0,
      sign (χ (∑ j ∈ s, c j * (x + v j)⁻¹))| ≤
      (2*(s.card:ℝ)-1) * Real.sqrt (Fintype.card E)

def beta (q m : ℕ) := ((2*(m:ℝ)-1)*Real.sqrt q + m)/q

theorem beta_mono {q a b : ℕ} (h : a ≤ b) : beta q a ≤ beta q b := by
  have he : (a:ℝ) ≤ b := by exact_mod_cast h
  unfold beta
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) he

def scale (χ : Mask E) (c : E) : Mask E where
  toFun x := χ (c*x)
  map_add' x y := by rw [mul_add,map_add]
  map_smul' t x := by rw [mul_smul_comm,map_smul]; rfl

theorem represent {χ : Mask E} (hχ : χ ≠ 0) : Function.Surjective (scale χ) := by
  apply Function.Bijective.surjective
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,mask_count.symm⟩
  intro a b hab
  by_contra hn
  apply hχ
  apply LinearMap.ext
  intro x
  have he : χ ((a-b)*(x/(a-b))) = 0 := by
    rw [sub_mul,map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hab _)
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hn)] at he
  exact he

omit [Algebra F E] in
theorem restore (s : Finset J) (v : J → E) (g : E → ℝ)
    (hg : ∀ x, |g x| ≤ 1) {B : ℝ} (h : |∑ x : E with ∀ j ∈ s, x + v j ≠ 0, g x| ≤ B) :
    |∑ x, g x| ≤ B + s.card := by
  let p := fun x => ∀ j ∈ s, x + v j ≠ 0
  have hc : (univ.filter (fun x => ¬p x)).card ≤ s.card := by
    refine le_trans (card_le_card ?_) (card_image_le (f := fun j => -v j) (s := s))
    intro x hx
    have hn := (mem_filter.mp hx).2
    unfold p at hn
    push Not at hn
    obtain ⟨j,hj,hxj⟩ := hn
    exact mem_image.mpr ⟨j,hj,neg_eq_of_add_eq_zero_left hxj⟩
  rw [← sum_filter_add_sum_filter_not univ p]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => hg x)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem parity (hw : SimplePoleBound E) (s : Finset J) (v : J → E) (l : J → Mask E)
    (hs : s.Nonempty) (hv : Set.InjOn v s) (hl : ∀ j ∈ s, l j ≠ 0) :
    |𝔼 x : E, sign (∑ j ∈ s, l j (x+v j)⁻¹)| ≤ beta (Fintype.card E) s.card := by
  obtain ⟨i,hi⟩ := hs
  choose c hc using fun j => represent (hl i hi) (l j)
  have hn (j) (hj : j ∈ s) : c j ≠ 0 := by
    intro he
    apply hl j hj
    rw [← hc,he]
    ext x; simp [scale]
  have he (x : E) : ∑ j ∈ s, l j (x+v j)⁻¹ =
      l i (∑ j ∈ s, c j * (x+v j)⁻¹) := by
    rw [map_sum]
    exact sum_congr rfl fun j _ => (DFunLike.congr_fun (hc j) _).symm
  simp_rw [he]
  rw [expect_eq_sum_div_card,card_univ,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (restore s v _ (fun x => (abs_sign _).le)
    (hw J s v c _ ⟨i,hi⟩ hv hn (hl _ hi))) (by positivity)

end Arithmetic
