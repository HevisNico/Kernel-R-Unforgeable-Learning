module

public import ExposureDistance
public import KernelSampling

/-! Real Walsh characters of a finite binary vector space, in arbitrary
coordinates. Orthogonality is proved by translating a nonzero character. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open scoped ProbeBounds.Sampling

def sign (x : F) : ℝ := if x = 0 then 1 else -1

theorem cases_bit (x : F) : x = 0 ∨ x = 1 := by
  obtain ⟨b,rfl⟩ := bit.surjective x
  cases b <;> decide

theorem double_zero (x : F) : x+x = 0 := by
  rcases cases_bit x with rfl|rfl <;> decide

theorem sign_zero : sign 0 = 1 := by simp [sign]

theorem sign_add (x y : F) : sign (x+y) = sign x * sign y := by
  rcases cases_bit x with rfl|rfl <;> rcases cases_bit y with rfl|rfl <;>
    simp [double_zero,sign]

theorem sign_sum {I : Type} (s : Finset I) (f : I → F) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,sign_add,ih]

theorem abs_sign (x : F) : |sign x| = 1 := by unfold sign; split <;> norm_num

variable {V X : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype X]

abbrev Mask (V : Type) [AddCommGroup V] [Module F V] := V →ₗ[F] F

def Bias (g : X → V) (β : ℝ) :=
  ∀ l : Mask V, l ≠ 0 → |𝔼 x, sign (l (g x))| ≤ β

theorem mask_count : Fintype.card (Mask V) = Fintype.card V := by
  rw [ProbeBounds.Sampling.maps_card,Module.card_eq_pow_finrank (K := F) (V := V)]

omit [Module F V] in
theorem cancel_sign {g : V → F} (v : V) (h : ∀ x, g (x+v) = g x + 1) :
    (𝔼 x, sign (g x)) = 0 := by
  have he := Fintype.expect_equiv (Equiv.addRight v) (fun x => sign (g (x+v)))
    (fun x => sign (g x)) (fun _ => rfl)
  simp_rw [h,sign_add,← expect_mul,show sign 1 = -1 by simp [sign]] at he
  linarith

theorem cancel_mask {l : Mask V} (hl : l ≠ 0) : (𝔼 v, sign (l v)) = 0 := by
  have hv : ∃ v, l v ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  obtain ⟨v,hv⟩ := hv
  exact cancel_sign v fun x => by rw [map_add,(cases_bit _).resolve_left hv]

theorem orthogonal (v : V) :
    (𝔼 l : Mask V, sign (l v)) = if v = 0 then 1 else 0 := by
  by_cases hv : v = 0
  · simp [hv,sign_zero]
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F hv
  rw [ite_eq_right hv]
  exact cancel_sign l fun m => by rw [LinearMap.add_apply,hl]

theorem mask_sum (v w : V) :
    (∑ l : Mask V, sign (l v)*sign (l w)) = if v = w then (Fintype.card V : ℝ) else 0 := by
  have hv : -w = w := by
    have h : (1:F)+1 = 0 := by decide
    have e := congrArg (fun c : F => c • w) h
    rw [add_smul,one_smul,zero_smul] at e
    exact (neg_eq_of_add_eq_zero_left e)
  have he := orthogonal (v-w)
  rw [expect_eq_sum_div_card,card_univ,mask_count,div_eq_iff (by positivity),
    sub_eq_zero,sub_eq_add_neg,hv] at he
  simpa only [map_add,sign_add,ite_mul,one_mul,zero_mul] using he

end Exposure
