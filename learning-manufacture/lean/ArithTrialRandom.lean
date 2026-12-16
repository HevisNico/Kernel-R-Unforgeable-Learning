module

public import ArithTrialTime
public import ArithLower

/-! Bound the correlation for any independent finite coin law.
The paid clock counts both ordinary queries and idle layers. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {I Q Ω : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  {a T T₀ S k b : ℕ} {f : (I → F) → ℝ} (D : Ω → Interleaved I Q)
  (out : Ω → Q × Tape Q T a → ℝ)

def paid (P : Interleaved I Q) (a T : ℕ) (x : I → F) :=
  T - (P.run a T x).2.val.length

theorem random (unit : ∀ c s, |out c s| ≤ 1) (hf : ∀ x, |f x| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < budget (Fintype.card I) S a)
    (hn : 2^(70*k)*(2*budget (Fintype.card I) S a) ≤ Fintype.card I)
    (hw : Fintype.card Q ≤ 2^S) (ht : T ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shiftBits k)
    (hard : Twisted (Fintype.card I/2^(k+1)) f (1/2^b))
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |∑ c, μ c * 𝔼 x, f x * out c ((D c).run a T x)| ≤ error k b := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (show
    ∑ c, μ c * error k b = error k b by rw [← sum_mul,hμ,one_mul]).le)
  apply sum_le_sum
  intro c _
  rw [abs_mul,abs_of_nonneg (hu c)]
  exact mul_le_mul_of_nonneg_left ((D c).time _ (unit c) hf hk hS hn hw ht hb hard) (hu c)

omit [Fintype I] [DecidableEq I] [Fintype Q] in
theorem horizon (ht : ∀ c x, (D c).paid a T x ≤ T₀)
    (μ : Ω → ℝ) (hμ : ∑ c, μ c = 1) : T ≤ T₀ + a := by
  have hn : Nonempty Ω := by
    by_contra! h
    simp at hμ
  obtain ⟨c⟩ := hn
  have hl := ((D c).run a T 0).2.property
  have hu := ht c 0
  unfold paid at hu
  omega

end Interleaved

end Arithmetic
