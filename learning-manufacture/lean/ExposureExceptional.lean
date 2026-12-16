module

public import ExposureFractions

/-! Exceptional leaves after an adaptively selected prefix. The fraction
on each translated face is controlled even when the suffix depends on the entire prefix. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty Y]
  {m e : ℕ} {η H δ : ℝ} {p : (Word m → Y) → Prop}

theorem exceptional_leaves {f : Bits I → Y} (hl : TableLaw f (m+e) δ)
    {S : Bits I → Finset I} (hs : ∀ x, (S x).card = m+e)
    (ht : ∀ x y, agrees (S x) x y → S y = S x)
    (hp : prob p ≤ Real.exp (-H)) (hH : 0 ≤ H) (hη : 0 ≤ η)
    {q : Bits I → Prop} (hq : Leaves e S f p q) :
    prob q ≤ η + (Fintype.card I).choose (m+e) * (suffixCost m e η H + δ) := by
  let bad := fun (s : Finset I) x => ∃ h : s.card = m+e,
    tooMany η p (orderBits (m := m) (e := e) s h) (table f s x)
  have he (s : Finset I) (h : s.card = m+e) :
      prob (bad s) ≤ suffixCost m e η H + δ := by
    let a := orderBits (m := m) (e := e) s h
    refine le_trans (prob_mono ?_) ((hl s h (tooMany η p a)).trans
      (add_le_add_left ?_ δ))
    · exact fun _ hh => hh.choose_spec
    convert suffix_tail hp hH η a using 3

  rw [prob,resample_shift S ht]
  refine le_trans ?_ (add_le_add_right (selected S hs bad he) η)
  rw [prob,← Fintype.expect_const (ι := Bits I) η,← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases hb : bad (S x) x
  · rw [show ind (bad (S x) x) = 1 by simp [ind,hb]]
    apply expect_le univ_nonempty
    intro z _
    unfold ind
    split <;> linarith
  obtain ⟨l,hl',hu⟩ := hq x (hs x)
  refine (row_fraction _ _ hu).trans (le_add_of_le_of_nonneg ?_ (indicator_nonneg _))
  exact le_of_not_gt fun h => hb ⟨hs x,l,hl',h⟩

end Exposure
