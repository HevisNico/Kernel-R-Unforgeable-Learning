module

public import ArithEpochTime
public import ArithEpochClip

/-! Shorten each tape's clock before averaging. A common upper bound
on total elapsed time is sufficient even with state-triggered switches. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {I V Q Ω : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  [Fintype Q] [Fintype Ω] {e T S k b : ℕ} {f : V → ℝ}
  (D : Ω → Epochs I V Q e T) (out : Ω → History Q e T → ℝ)

theorem random (unit : ∀ c y, |out c y| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (he : 0 < e)
    (hs : 0 < S) (hk : k = parameter e (Fintype.card I) S) (hl : threshold e ≤ k)
    (hw : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).elapsed x ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shift (4*e) k)
    (hard : SmallCubes I e (Fintype.card I/2^(k+1)) b f)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |∑ c, μ c * 𝔼 x, f x * out c ((D c).run x)| ≤ e*error k b := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (show
    ∑ c, μ c * (e*error k b) = e*error k b by rw [← sum_mul,hμ,one_mul]).le)
  apply sum_le_sum
  intro c _
  rw [abs_mul,abs_of_nonneg (hu c)]
  apply mul_le_mul_of_nonneg_left _ (hu c)
  rcases le_total T (k*Fintype.card I) with h|h
  · exact (D c).time _ (unit c) hf he hs hk hl hw h hb hard
  have hh := ((D c).clip h).time (fun y => out c (fun i => extend h (y i)))
    (fun _ => unit c _) hf he hs hk hl hw le_rfl hb hard
  simpa only [(D c).clip_run h _ (ht c _)] using hh

end Epochs

end Arithmetic
