module

public import ArithEpochSum

/-! Use one colouring for all epochs. A union bound over the actual
path needs no independence between the epoch failure events. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
namespace Epochs
variable {I V Q : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V]
  {e T r k m B : ℕ} {v : ℝ} (D : Epochs I V Q e T)

theorem failure_le (hb : 0 < B) (hr : 0 < r)
    (ht : 4*(r*B) ≤ (4*k+1)*Fintype.card I)
    (hv : 0 ≤ v) (hm : m+v ≤ 7*(Fintype.card I:ℝ)/(8*2^k)) (x : V) :
    Exposure.prob (fun c : Fin r → Bool => ¬D.good B m (D.run x) c x) ≤
      e*failure r B v := by
  let P := fun i => D.simulation (D.run x) i
  let w := D.word (D.run x) x
  let bad := fun i (c : Fin r → Bool) => ¬ keep ((P i).path B (w i)) m c
  have hh (i : Fin e) : Exposure.prob (bad i) ≤ failure r B v := by
    have hu := colors (P := (P i).path (r := r) B (w i)) (B := B) (fun j => (P i).cap _ _ _ _)
      hb (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hv hm
    rw [Fintype.card_fin] at hu
    exact hu
  have h := union_bound univ bad (q := fun c => ¬D.good B m (D.run x) c x)
    (by
      intro c hc
      obtain ⟨i,hi⟩ := not_forall.mp hc
      exact ⟨i,mem_univ _,hi⟩) (fun i _ => hh i)
  rwa [card_univ,Fintype.card_fin] at h

variable [Fintype V] [Fintype Q] {f : V → ℝ} {b : ℕ} (out : History Q e T → ℝ)

theorem direct (unit : ∀ y, |out y| ≤ 1) (hf : ∀ x, |f x| ≤ 1)
    (hT : T ≤ r*B) (he : 0 < e) (hl : b ≤ m) (hu : m ≤ Fintype.card I)
    (hard : SmallCubes I e m b f) (hb : 0 < B) (hr : 0 < r)
    (ht : 4*(r*B) ≤ (4*k+1)*Fintype.card I)
    (hv : 0 ≤ v) (hm : m+v ≤ 7*(Fintype.card I:ℝ)/(8*2^k)) :
    |𝔼 x, f x * out (D.run x)| ≤ e*failure r B v + (count Q e T r : ℝ)*(1/2^b) := by
  let G := fun (x : V) (c : Fin r → Bool) => f x * D.retained out B m c x
  let H := fun x => f x * out (D.run x)
  have hc (x) : |H x - 𝔼 c, G x c| ≤ e*failure r B v := by
    rw [← Fintype.expect_const (ι := Fin r → Bool) (H x),← expect_sub_distrib]
    refine (avg_abs_le _).trans ((expect_le_expect ?_).trans (D.failure_le hb hr ht hv hm x))
    intro c _
    by_cases h : D.good B m (D.run x) c x
    · simp [G,H,retained,h,ind]
    simp only [G,H,retained,ite_eq_right h,mul_zero,sub_zero,ind,ite_eq_left h,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (unit _)
  have hh : |(𝔼 x, H x) - 𝔼 x, 𝔼 c, G x c| ≤ e*failure r B v := by
    rw [← expect_sub_distrib]
    exact (avg_abs_le _).trans (expect_le univ_nonempty (fun x _ => hc x))
  have hh' := abs_sub_le (𝔼 x, H x) (𝔼 x, 𝔼 c, G x c) 0
  rw [sub_zero,sub_zero] at hh'
  refine hh'.trans (add_le_add hh ?_)
  rw [expect_comm]
  exact (avg_abs_le _).trans (expect_le univ_nonempty (fun c _ => D.records out unit hT he hl hu hard c))

end Epochs

end Arithmetic
