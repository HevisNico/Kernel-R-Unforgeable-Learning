module

public import ExposureSuffix

/-! Transfer the fraction of rare rows uniformly over adaptive suffixes.
The row property may itself quantify over all second-stage predictors. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I Y J : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty Y]
  [Fintype J] {m e : ℕ} {η H δ : ℝ} {p : (Word m → Y) → Prop}

def tooMany (η : ℝ) (p : (Word m → Y) → Prop) (a : J ≃ Word (m+e)) (f : J → Y) :=
  ∃ l ∈ layouts m e, η < prob (fun i => p (row (a.trans l) f i))

def suffixCost (m e : ℕ) (η H : ℝ) :=
  (2*(m+2:ℝ))^(2^e)*Real.exp (-(η*2^e*H))

theorem row_union {L Z M : Type} [Fintype L] [Nonempty L] [Fintype Z] [DecidableEq Z]
    {u : (Z → Y) → Prop} (hu : prob u ≤ Real.exp (-H)) (hH : 0 ≤ H) (a : ℝ)
    (s : Finset M) (E : M → J ≃ L × Z) :
    prob (fun g => ∃ j ∈ s, a < prob (fun i => u (row (E j) g i))) ≤
      s.card * ((2:ℝ)^Fintype.card L * Real.exp (-(a*Fintype.card L*H))) := by
  refine union_bound s (fun j g => a < prob (fun i => u (row (E j) g i)))
    (fun _ h => h) ?_
  intro j _
  refine rows ?_ hH a (E j)
  convert hu using 3

theorem suffix_tail (hp : prob p ≤ Real.exp (-H)) (hH : 0 ≤ H) (η : ℝ)
    (a : J ≃ Word (m+e)) :
    prob (tooMany η p a) ≤ suffixCost m e η H := by
  have hc : ((layouts m e).card:ℝ) ≤ (m+2:ℝ)^(2^e) := by
    exact_mod_cast (Nat.le_mul_of_pos_right _ (by omega : 0 < m+e+2)).trans (layout_count m e)
  have he := row_union hp hH η (layouts m e) (fun l => a.trans l)
  rw [show Fintype.card (Word e) = 2^e by simp [Word,Bits],Nat.cast_pow,Nat.cast_ofNat] at he
  refine he.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  rw [suffixCost,mul_pow,← mul_assoc,mul_comm ((m+2:ℝ)^(2^e))]

omit [Fintype Y] [Nonempty Y] in
theorem row_fraction (E : J ≃ Word e × Word m) (g : J → Y)
    {q : J → Prop} (hq : ∀ z, q z → p (row E g (E z).1)) :
    prob q ≤ prob (fun i => p (row E g i)) := by
  refine (prob_mono hq).trans_eq ?_
  have he := Fintype.expect_equiv E (fun z => ind (p (row E g (E z).1)))
    (fun z => ind (p (row E g z.1))) (fun _ => rfl)
  rw [← univ_product_univ,expect_product] at he
  simpa only [prob,Fintype.expect_const] using he

def orderBits (s : Finset I) (hs : s.card = m+e) : Bits ↥s ≃ Word (m+e) :=
  Equiv.arrowCongr (Fintype.equivFinOfCardEq (by rwa [Fintype.card_coe])) (Equiv.refl Bool)

def Leaves (e : ℕ) (S : Bits I → Finset I) (f : Bits I → Y)
    (p : (Word m → Y) → Prop) (q : Bits I → Prop) : Prop :=
  ∀ x (hs : (S x).card = m+e), ∃ l ∈ layouts m e, ∀ z, q (shift (S x) x z) →
    p (row ((orderBits (m := m) (e := e) _ hs).trans l) (table f (S x) x)
      (((orderBits (m := m) (e := e) _ hs).trans l) z).1)

end Exposure
