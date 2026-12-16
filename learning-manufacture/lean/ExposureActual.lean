module

public import ExposurePhysical

/-! For any suffix layout fixed by the adaptive prefix, control its real
residual row without a translation-invariance assumption on the bad property. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I Y J : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty Y]
  [Fintype J] [DecidableEq J] {m e : ℕ} {η H δ : ℝ} {p : (Word m → Y) → Prop}

def rowRisk (p : (Word m → Y) → Prop) (η : ℝ) (a : Bits J ≃ Word (m+e))
    (g : Bits J → Y) :=
  ∃ t : Bits J, tooMany η p ((toggle t).trans a) g

theorem row_risk (hp : prob p ≤ Real.exp (-H)) (hH : 0 ≤ H) (η : ℝ)
    (a : Bits J ≃ Word (m+e)) :
    prob (rowRisk p η a) ≤ 2^(m+e)*suffixCost m e η H := by
  have hu (t : Bits J) :
      prob (tooMany η p ((toggle t).trans a)) ≤ suffixCost m e η H := by
    convert suffix_tail hp hH η ((toggle t).trans a) using 3
  have he := union_bound (univ : Finset (Bits J)) (fun t => tooMany η p ((toggle t).trans a))
    (q := rowRisk p η a) (by rintro _ ⟨t,ht⟩; exact ⟨t,mem_univ _,ht⟩)
    (fun t _ => hu t)
  have hc : Fintype.card (Bits J) = 2^(m+e) :=
    (Fintype.card_congr a).trans (by simp [Word,Bits])
  rwa [card_univ,hc,Nat.cast_pow,Nat.cast_ofNat] at he

theorem actual_leaves {f : Bits I → Y} (hl : TableLaw f (m+e) δ)
    {S : Bits I → Finset I} (hs : ∀ x, (S x).card = m+e)
    (ht : ∀ x y, agrees (S x) x y → S y = S x)
    (hp : prob p ≤ Real.exp (-H)) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (L : Bits I → Layout m e) (hL : ∀ x, L x ∈ layouts m e)
    (hfix : ∀ x y, agrees (S x) x y → L y = L x) :
    prob (fun x => p (actualRow f (S x) (hs x) (L x) x)) ≤ η + (Fintype.card I).choose (m+e) * (2^(m+e)*suffixCost m e η H + δ) := by
  let bad := fun (s : Finset I) x => ∃ h : s.card = m+e,
    rowRisk p η (orderBits (m := m) (e := e) s h) (table f s x)
  have he (s : Finset I) (h : s.card = m+e) :
      prob (bad s) ≤ 2^(m+e)*suffixCost m e η H + δ := by
    let a := orderBits (m := m) (e := e) s h
    refine le_trans (prob_mono ?_) ((hl s h (rowRisk p η a)).trans
      (add_le_add_left ?_ δ))
    · exact fun _ hh => hh.choose_spec
    convert row_risk hp hH η a using 3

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
  let a := (toggle (inside (S x) x)).trans (orderBits (m := m) (e := e) (S x) (hs x))
  refine (row_fraction (a.trans (L x)) (table f (S x) x) (p := p) ?_).trans
    (le_add_of_le_of_nonneg ?_ (indicator_nonneg _))
  · intro z hz
    have hh : agrees (S x) x (shift (S x) x z) := fun i hi => by simp [shift,hi]
    have he := ht _ _ hh
    have hw := hfix _ _ hh
    rw [hw,actualRow_eq f he _ (hs x) (L x),row_shift] at hz
    exact hz
  exact le_of_not_gt fun h => hb ⟨hs x,inside (S x) x,L x,hL x,h⟩

end Exposure
