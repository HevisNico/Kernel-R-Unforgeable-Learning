module

public import ArithPowerTime

/-! A polynomial reply gates the input without increasing the two-tree
bound for twisted tests. Iterate along any fixed adaptive path. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {I : Type} [Fintype I] [DecidableEq I] {a m : ℕ} {ε : ℝ} {f : (I → F) → ℝ}

def Twisted (m : ℕ) (f : (I → F) → ℝ) (ε : ℝ) :=
  ∀ p : (I → F) → F, DegreeAtMost Four p → Tests m (fun x => f x * sign (p x)) ε

omit [Fintype I] [DecidableEq I] in
theorem DegreeAtMost.plus {p q : (I → F) → F}
    (hp : DegreeAtMost Four p) (hq : DegreeAtMost Four q) :
    DegreeAtMost Four (fun x => p x + q x) := by
  intro h
  obtain ⟨c,hc⟩ := hp h
  obtain ⟨d,hd⟩ := hq h
  exact ⟨c+d,fun x => by rw [sum_add_distrib,hc,hd]⟩

theorem Twisted.test (hf : Twisted m f ε) : Tests m f ε := by
  simpa only [sign_zero,mul_one] using
    hf (fun _ => 0) (fun _ => ⟨0,fun _ => by simp⟩)

theorem Twisted.gate (hf : Twisted m f ε) {q : (I → F) → F}
    (hq : DegreeAtMost Four q) (y : F) :
    Twisted m (fun x => ind (q x = y) * f x) ε := by
  intro p hp R T hR hr hT ht
  let v := fun x => (R.run x).re * (T.run x).re
  have he (x) : ind (q x = y) * f x * sign (p x) * v x =
      (f x * sign (p x) * v x + sign y * (f x * sign (p x + q x) * v x))/2 := by
    have hg : ind (q x = y) = (1 + sign y * sign (q x))/2 := by
      rcases cases_bit (q x) with e|e <;> rcases cases_bit y with rfl|rfl <;>
        norm_num [ind,sign,e]
    rw [sign_add,hg]
    ring
  change |𝔼 x, ind (q x = y) * f x * sign (p x) * v x| ≤ ε
  simp_rw [he,← expect_div,expect_add_distrib,← mul_expect,abs_div]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_sign,one_mul,mul_two]
  exact add_le_add (hf p hp R T hR hr hT ht)
    (hf _ (hp.plus hq) R T hR hr hT ht)

theorem Twisted.filter (hf : Twisted m f ε) (q : Fin a → (I → F) → F)
    (hq : ∀ i, DegreeAtMost Four (q i)) (y : Fin a → F) (s : Finset (Fin a)) :
    Twisted m (fun x => ind (∀ i ∈ s, q i x = y i) * f x) ε := by
  induction s using Finset.induction_on with
  | empty => simpa [ind] using hf
  | @insert i s hi ih =>
    have he (x) : ind (∀ j ∈ insert i s, q j x = y j) * f x =
        ind (q i x = y i) * (ind (∀ j ∈ s, q j x = y j) * f x) := by
      by_cases h : q i x = y i <;> simp [h,ind]
    simp_rw [he]
    exact ih.gate (hq i) (y i)

end Arithmetic
