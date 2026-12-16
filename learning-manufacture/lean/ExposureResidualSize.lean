module

public import ExposureSignTail

/-! At each transcript the observer may select any predictor of the given
size. The description count is paid inside each exceptional row. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E]
  {m e s : ℕ} {ρ η δ : ℝ}

def predictable (s : ℕ) (ρ : ℝ) (g : Word m → F) :=
  ∃ D : Description m s, ρ ≤ |𝔼 x, predictor D x * sign (g x)|

def rate (m : ℕ) (ρ : ℝ) := (2:ℝ)^m * ρ^2/4

private theorem combine_risks (a b : ℝ) (hs : 2*a ≤ Real.exp (b/4)) :
    a*(2*Real.exp (-(b/2))) ≤ Real.exp (-(b/4)) := by
  rw [← mul_assoc,mul_comm a]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
  rw [← Real.exp_add,show b/4 + -(b/2) = -(b/4) by ring]

private theorem same_probability {X : Type} (a b : Fintype X) (p : X → Prop) :
    @prob _ a p = @prob _ b p := by
  cases Subsingleton.elim a b
  rfl

private theorem rare_limit {X D : Type} [Fintype X] [Fintype D]
    (p : D → X → Prop) (b : ℝ)
    (hs : 2*(Fintype.card D:ℝ) ≤ Real.exp (b/4))
    (h : ∀ d, prob (p d) ≤ 2*Real.exp (-(b/2))) :
    prob (fun x => ∃ d, p d x) ≤ Real.exp (-(b/4)) := by
  have he := union_bound univ p (q := fun x => ∃ d, p d x)
    (by rintro x ⟨d,hx⟩; exact ⟨d,mem_univ _,hx⟩) (fun d _ => h d)
  rw [card_univ] at he
  exact he.trans (combine_risks _ _ hs)

private theorem rare_one {X : Type} [Fintype X] [Nonempty X] [u : Fintype (X → F)]
    (g : X → ℝ) (hg : ∀ i, |g i| ≤ 1) (hρ : 0 ≤ ρ) :
    @prob _ u (fun f : X → F => ρ ≤ |𝔼 i, g i * sign (f i)|) ≤
      2*Real.exp (-(Fintype.card X*ρ^2/2)) :=
  (same_probability u _ _).le.trans (sign_tail g hg hρ)

theorem rare_predictors (hρ : 0 ≤ ρ) (hs : 2*(descriptions m s:ℝ) ≤ Real.exp (rate m ρ)) :
    prob (predictable (m := m) s ρ) ≤ Real.exp (-(rate m ρ)) := by
  have hc : (Fintype.card (Word m):ℝ) = 2^m := by simp [Word,Bits]
  apply rare_limit (fun d : Description m s => fun g : Word m → F =>
    ρ ≤ |𝔼 x, predictor d x * sign (g x)|) ((2:ℝ)^m * ρ^2)
  · rw [description_count]; exact hs
  intro d
  rw [← hc]
  exact rare_one _ (fun x => (predictor_unit d x).le) hρ

theorem selected_size {f : Bits I → F} (hl : TableLaw f (m+e) δ)
    {S : Bits I → Finset I} (hs : ∀ x, (S x).card = m+e)
    (ht : ∀ x y, agrees (S x) x y → S y = S x)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hd : 2*(descriptions m s:ℝ) ≤ Real.exp (rate m ρ))
    {q : Bits I → Prop} (hq : Leaves e S f (predictable (m := m) s ρ) q) :
    prob q ≤ η + (Fintype.card I).choose (m+e) * (suffixCost m e η (rate m ρ) + δ) :=
  exceptional_leaves hl hs ht (rare_predictors hρ hd) (by unfold rate; positivity) hη hq

theorem residual_size (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0)
    {S : Bits I → Finset I} (hs : ∀ x, (S x).card = m+e)
    (ht : ∀ x y, agrees (S x) x y → S y = S x)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hd : 2*(descriptions m s:ℝ) ≤ Real.exp (rate m ρ))
    {q : Bits I → Prop} (hq : Leaves e S (inverse B χ) (predictable (m := m) s ρ) q) :
    prob q ≤ η + (Fintype.card I).choose (m+e) *
      (suffixCost m e η (rate m ρ) + delta (Fintype.card E) 2 (2^(m+e))) := by
  have hu : Function.Surjective χ := by
    have he : ∃ v, χ v ≠ 0 := by
      by_contra! h
      exact hχ (LinearMap.ext h)
    obtain ⟨v,hv⟩ := he
    intro b
    exact ⟨b • v,by rw [map_smul,(cases_bit _).resolve_left hv,smul_eq_mul,mul_one]⟩
  have hh := inverse_law hw B hu (m+e)
  rw [ZMod.card] at hh
  exact selected_size hh hs ht hρ hη hd hq

end Exposure
