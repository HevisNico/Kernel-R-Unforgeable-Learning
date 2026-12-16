module

public import ArithRecords

/-! The correlation of an adaptive layered program is at most the colour
failure probability plus the contribution from its state records. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] {r B m k T : ℕ}
  {ε v : ℝ} {f : (I → F) → ℝ} (P : Program I F Q) (out : Q → ℝ)

theorem direct (unit : ∀ q, |out q| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (hard : Tests m f ε)
    (hb : 0 < B) (hr : 0 < r) (ht : 4*(r*B) ≤ (4*k+1)*Fintype.card I)
    (hv : 0 ≤ v) (hm : m+v ≤ 7*(Fintype.card I:ℝ)/(8*2^k)) :
    |𝔼 x, f x * out (P.state x (r*B))| ≤ failure r B v + (Fintype.card Q:ℝ)^r * ε := by
  let G := fun (x : I → F) (c : Fin r → Bool) => f x * retained P out B m c x
  let H := fun x => f x * out (P.state x (r*B))
  have hl (x) : |H x - 𝔼 c, G x c| ≤ failure r B v := by
    have hu := colors (P := P.path (r := r) B x) (B := B) (fun j => P.cap _ _ _ _)
      hb (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hv hm
    rw [Fintype.card_fin] at hu
    rw [← Fintype.expect_const (ι := Fin r → Bool) (H x),← expect_sub_distrib]
    refine (avg_abs_le _).trans ((expect_le_expect ?_).trans hu)
    intro c _
    by_cases h : keep (P.path B x) m c
    · simp [G,H,retained,h,ind]
    simp only [G,H,retained,ite_eq_right h,mul_zero,sub_zero,ind,ite_eq_left h,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (unit _)
  have he : |𝔼 x, 𝔼 c, G x c| ≤ (Fintype.card Q:ℝ)^r * ε := by
    rw [expect_comm]
    exact (avg_abs_le _).trans (expect_le univ_nonempty (fun c _ => records P out unit hard c))
  have hh : |(𝔼 x, H x) - 𝔼 x, 𝔼 c, G x c| ≤ failure r B v := by
    rw [← expect_sub_distrib]
    exact (avg_abs_le _).trans (expect_le univ_nonempty (fun x _ => hl x))
  have hh' := abs_sub_le (𝔼 x, H x) (𝔼 x, 𝔼 c, G x c) 0
  rw [sub_zero,sub_zero] at hh'
  exact hh'.trans (add_le_add hh he)

theorem padded_bound (unit : ∀ q, |out q| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (hard : Tests m f ε)
    (hb : 0 < B) (hr : 0 < r) (ht : 4*(r*B) ≤ (4*k+1)*Fintype.card I)
    (hv : 0 ≤ v) (hm : m+v ≤ 7*(Fintype.card I:ℝ)/(8*2^k)) (h : T ≤ r*B) :
    |𝔼 x, f x * out (P.state x T)| ≤ failure r B v + (Fintype.card Q:ℝ)^r * ε := by
  simpa only [Program.padded,min_eq_right h] using
    direct (P.pad T) out unit hf hard hb hr ht hv hm

end Arithmetic
