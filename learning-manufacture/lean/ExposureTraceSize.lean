module

public import ExposureTraceTable
public import ExposureActualSize

/-! Size-bounded predictors after observing a transcript, including
the passage to actual descriptions, with an explicit table error. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E]
  {m e s : ℕ} {ρ η δ : ℝ}

theorem residual_size (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0)
    {S : Bits I → Finset I} (hs : ∀ x, (S x).card = m+e)
    (ht : ∀ x y, agrees (S x) x y → S y = S x)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hd : 2*(descriptions m s:ℝ) ≤ Real.exp (rate m ρ))
    {q : Bits I → Prop} (hq : Leaves e S (inverse B χ) (predictable (m := m) s ρ) q) :
    prob q ≤ η + (Fintype.card I).choose (m+e) *
      (suffixCost m e η (rate m ρ) + TraceBounds.delta (Fintype.card E) 2 (2^(m+e))) := by
  have hu : Function.Surjective χ := by
    have he : ∃ v, χ v ≠ 0 := by
      by_contra! h
      exact hχ (LinearMap.ext h)
    obtain ⟨v,hv⟩ := he
    intro b
    exact ⟨b • v,by rw [map_smul,(cases_bit _).resolve_left hv,smul_eq_mul,mul_one]⟩
  have hh := inverse_law B hu (m+e)
  rw [ZMod.card] at hh
  exact selected_size hh hs ht hρ hη hd hq

theorem actual_size (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0)
    {S : Bits I → Finset I} (hs : ∀ x, (S x).card = m+e)
    (ht : ∀ x y, agrees (S x) x y → S y = S x)
    (L : Bits I → Layout m e) (hL : ∀ x, L x ∈ layouts m e)
    (hfix : ∀ x y, agrees (S x) x y → L y = L x)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hm : 2 ≤ m) (hz : 1 ≤ s) (hu : s ≤ 2^m)
    (hb : 40*(m:ℝ)*s ≤ 2^m*ρ^2) :
    prob (fun x => predictable s ρ (actualRow (inverse B χ) (S x) (hs x) (L x) x)) ≤
      η + (Fintype.card I).choose (m+e) *
        (2^(m+e)*suffixCost m e η (rate m ρ) + TraceBounds.delta (Fintype.card E) 2 (2^(m+e))) := by
  have hd := size_budget hm hz hu hb
  have honto : Function.Surjective χ := by
    have he : ∃ v, χ v ≠ 0 := by
      by_contra! h
      exact hχ (LinearMap.ext h)
    obtain ⟨v,hv⟩ := he
    intro b
    exact ⟨b • v,by rw [map_smul,(cases_bit _).resolve_left hv,smul_eq_mul,mul_one]⟩
  have hh := inverse_law B honto (m+e)
  rw [ZMod.card] at hh
  exact actual_leaves hh hs ht (rare_predictors hρ hd) (by unfold rate; positivity)
    hη L hL hfix

end Exposure.TraceBounds
